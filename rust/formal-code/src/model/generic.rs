//! What a name stands for in a generic function or a generic alias.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    borrows::{
        any_in,
        binds,
    },
    lean::defined,
    lent::Done,
    modules::{
        Module,
        words_of,
    },
    outside::STATE,
    passed::is_function,
    shared::is_plain_type,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Signature,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        width_of,
    },
};

const ITERATORS: [&str; 7] = [
    "IntoIterator",
    "Iterator",
    "std::iter::IntoIterator",
    "std::iter::Iterator",
    "core::iter::IntoIterator",
    "core::iter::Iterator",
    "iter::IntoIterator",
];
const ONE_USE: &str =
    "formal models a generic type only when its bound allows one use, such as `AsRef<str>`";

#[derive(Clone)]
pub(super) struct Instance<'t> {
    pub(super) at: usize,
    pub(super) generics: Vec<(&'t str, Type)>,
}

#[derive(Clone)]
pub(super) struct Copy<'t> {
    node: Node<'t>,
    name: &'t str,
    function: Node<'t>,
    body: Node<'t>,
    generics: Vec<(&'t str, Type)>,
}

fn split(text: &str, mark: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0, 0);
    let mut before = ' ';
    for (at, letter) in text.char_indices() {
        let arrow = before == '-' && letter == '>';
        before = letter;
        match letter {
            _ if arrow => {}
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            letter if letter == mark && depth == 0 => {
                parts.push(text[start..at].trim());
                start = at + mark.len_utf8();
            }
            _ => {}
        }
    }
    parts.push(text[start..].trim());
    parts.retain(|part| !part.is_empty());
    parts
}

impl<'t> Translator<'_, 't> {
    fn bounds(&self, text: &str) -> Vec<String> {
        let plain = &self.syntax.language.plain_bounds;
        split(text, '+')
            .into_iter()
            .map(|bound| bound.split_whitespace().collect::<String>())
            .filter(|bound| !plain.contains(bound))
            .collect()
    }

    pub(super) fn stand_in(&mut self, node: Node<'t>, bounds: &str) -> Outcome<Type> {
        let own = |name: &str| {
            !self.look(&["unlike"], name).is_empty() || self.syntax.foreign(&self.from, name)
        };
        if let Some(name) = bounds
            .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
            .find(|name| !name.is_empty() && own(name))
        {
            if let Some(ty) = self.stands_outside(bounds) {
                return Ok(ty);
            }
            return Err(refusal(
                node,
                &format!("the file gives `{name}` a meaning of its own"),
            ));
        }
        let known = match self.bounds(bounds).as_slice() {
            [only] => self.syntax.language.stands.get(only),
            _ => None,
        };
        if known.is_none()
            && let [only] = self.bounds(bounds).as_slice()
            && let Some(item) = self.item_of(only)
        {
            return Ok(Type::List(Box::new(item)));
        }
        match known.map(String::as_str) {
            Some("text") => Ok(Type::Text(self.units())),
            Some("bytes") => Ok(Type::List(Box::new(Type::Int("u8")))),
            _ => self
                .stands_outside(bounds)
                .ok_or_else(|| refusal(node, ONE_USE)),
        }
    }

    pub(super) fn declared(&self, node: Node<'t>) -> Outcome<Vec<(&'t str, String)>> {
        let mut found: Vec<(&'t str, String)> = Vec::new();
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        let around = self.around(node).and_then(|held| self.syntax.form(held));
        let around = around.into_iter().flat_map(|form| form.all("generic"));
        for part in around.chain(form.all("generic")) {
            let text = self.syntax.text(part).trim();
            let extra = text.strip_prefix("where");
            let text = extra.unwrap_or(text).trim();
            let inner = text
                .strip_prefix('<')
                .and_then(|text| text.strip_suffix('>'));
            for held in split(inner.unwrap_or(text), ',') {
                let held = split(held, '=').first().copied().unwrap_or(held);
                let (name, bounds) = held.split_once(':').unwrap_or((held, ""));
                let name = name.trim();
                if name.starts_with('\'') || self.reach.open && name.starts_with("const ") {
                    continue;
                }
                let plain = |letter: char| letter.is_alphanumeric() || letter == '_';
                let known = found.iter().any(|(held, _)| *held == name);
                if self.reach.open && extra.is_some() && !known {
                    continue;
                }
                if !name.chars().all(plain) || self.declares(name) && !self.is_only_trait(name) {
                    return Err(self.unknown(part));
                }
                match found.iter_mut().find(|(held, _)| *held == name) {
                    Some((_, held)) => {
                        *held += "+";
                        *held += bounds;
                    }
                    None if extra.is_some() => return Err(refusal(node, ONE_USE)),
                    None => found.push((name, bounds.to_string())),
                }
            }
        }
        Ok(found)
    }

    /// Whether `name` names a trait here and nothing else. A type parameter with that name hides it.
    fn is_only_trait(&self, name: &str) -> bool {
        let held = self.look(&["record", "choice", "alias", "shortened", "unlike"], name);
        self.reach.open
            && !held.is_empty()
            && held.iter().all(|held| held.kind() == "trait_item")
            && !self.syntax.foreign(&self.from, name)
    }

    pub(super) fn constants(&self, node: Node<'t>) -> Vec<(&'t str, &'static str)> {
        let own = node.child_by_field_name("type_parameters");
        let around = self.around(node);
        let around = around.and_then(|held| held.child_by_field_name("type_parameters"));
        let mut found = Vec::new();
        for list in own.into_iter().chain(around) {
            let mut cursor = list.walk();
            for held in list.named_children(&mut cursor) {
                let part = |name: &str| held.child_by_field_name(name);
                if held.kind() == "const_parameter"
                    && let (Some(name), Some(ty)) = (part("name"), part("type"))
                    && let Some(width) = width_of(self.syntax.text(ty))
                {
                    found.push((self.syntax.text(name), width.name));
                }
            }
        }
        found
    }

    pub(super) fn around(&self, node: Node<'t>) -> Option<Node<'t>> {
        let mut above = node.parent();
        while let Some(held) = above {
            match self.syntax.form(held) {
                Some(form) if form.kind == "owner" => return Some(held),
                Some(form) if form.kind == "function" => return None,
                _ => above = held.parent(),
            }
        }
        None
    }

    pub(super) fn parameters(&self, node: Node<'t>) -> Outcome<Vec<(&'t str, Type)>> {
        let declared = self.declared(node)?.into_iter();
        Ok(declared
            .map(|(name, _)| (name, Type::Parameter(name.into())))
            .collect())
    }

    pub(super) fn owner_type(&mut self, function: Node<'t>) -> Outcome<Option<Type>> {
        let Some(owner) = self.owner(function) else {
            let above = function.parent().and_then(|body| body.parent());
            let above = above.filter(|held| held.kind() == "impl_item");
            let ty = above.and_then(|held| held.child_by_field_name("type"));
            return ty.map(|ty| self.ty(ty)).transpose();
        };
        let whole = self
            .around(function)
            .and_then(|held| self.syntax.form(held));
        let whole = whole.and_then(|form| form.part("whole"));
        self.ty(whole.unwrap_or(owner)).map(Some)
    }

    fn item_of(&self, bound: &str) -> Option<Type> {
        let inner = ITERATORS
            .iter()
            .find_map(|name| bound.strip_prefix(name)?.strip_prefix("<Item="))?;
        let inner = inner.strip_suffix('>')?;
        let word = inner.strip_prefix('&').unwrap_or(inner);
        let known = |word: &str| {
            let held = self.generics.iter().find(|(name, _)| *name == word);
            match word {
                _ if held.is_some() => held.map(|(_, ty)| ty.clone()),
                "str" | "String" => Some(Type::Text(self.units())),
                "char" => Some(Type::Char),
                "bool" => Some(Type::Bool),
                _ => width_of(word).map(|width| Type::Int(width.name)),
            }
        };
        if !word.starts_with('\'') {
            return known(word);
        }
        let ends = word.char_indices().skip(2).map(|(at, _)| &word[at..]);
        let found: Vec<Type> = ends.filter_map(known).collect();
        match found.as_slice() {
            [only] => Some(only.clone()),
            _ => None,
        }
    }

    fn own_trait(&self, bounds: &str) -> Option<String> {
        self.own_trait_in(&self.from, bounds)
    }

    pub(super) fn own_trait_in(&self, from: &Module, bounds: &str) -> Option<String> {
        let free = &self.syntax.language.free_bounds;
        let held = self.bounds(bounds);
        let is_free = |bound: &str| {
            let name = bound.split('<').next().unwrap_or(bound);
            free.iter().any(|held| held == name)
        };
        let mut held = held.into_iter().filter(|bound| !is_free(bound));
        let only = held.next().filter(|_| held.next().is_none())?;
        let found = self.syntax.items(&["unlike"], from, &only);
        let [found] = found.as_slice() else {
            return None;
        };
        let form = self.syntax.form(*found)?;
        let name = form
            .part("name")
            .filter(|_| form.setting("is") == Some("trait"));
        name.map(|name| self.syntax.text(name).to_string())
    }

    fn is_free(&self, bounds: &str) -> bool {
        let free = &self.syntax.language.free_bounds;
        self.bounds(bounds).iter().all(|bound| {
            let bound = bound.split('<').next().unwrap_or(bound);
            let name = bound.rsplit("ops::").next().unwrap_or(bound);
            free.iter().any(|held| held == name)
                && self.look(&["unlike"], bound).is_empty()
                && !self.syntax.foreign(&self.from, bound)
        })
    }

    fn is_view(&self, bounds: &str) -> bool {
        let views = &self.syntax.language.view_bounds;
        let own = |name: &str| {
            !self.look(&["unlike"], name).is_empty() || self.syntax.foreign(&self.from, name)
        };
        self.bounds(bounds).iter().all(|bound| {
            let name = bound.split('<').next().unwrap_or(bound);
            views.contains(bound) && !own(name)
        })
    }

    pub(super) fn generics(&mut self, node: Node<'t>) -> Outcome<Vec<(&'t str, Type)>> {
        let root = self.open.is_empty();
        let kept = self.generics.len();
        let mut generics = Vec::new();
        for (name, bounds) in self.declared(node)? {
            if is_function(&bounds)
                && let Some(ty) = self.stands_outside(&bounds)
            {
                generics.push((name, ty.clone()));
                self.generics.push((name, ty));
                continue;
            }
            if is_function(&bounds) {
                return Err(refusal(
                    node,
                    "this function receives a function, and formal has no inputs of that kind",
                ));
            }
            let ty = if root && self.is_free(&bounds) {
                self.chosen.push(format!("{name} = i64"));
                Type::Int("i64")
            } else if let Some(held) = self.own_trait(&bounds).filter(|_| root) {
                self.first_of(node, name, &held)?
            } else {
                self.stand_in(node, &bounds)?
            };
            generics.push((name, ty.clone()));
            self.generics.push((name, ty));
        }
        self.generics.truncate(kept);
        let read = root && self.reach.gap.is_none();
        if read && let Some(body) = self.syntax.form(node).and_then(|form| form.part("body")) {
            self.no_clash(node, node, body, &generics)?;
        }
        Ok(generics)
    }

    pub(super) fn copied_for(
        &mut self,
        node: Node<'t>,
        name: &'t str,
        function: Node<'t>,
        values: &[Value],
        functions: Vec<(&'t str, Type)>,
    ) -> Outcome<Rc<Done>> {
        let answer = function.child_by_field_name("return_type");
        if answer.is_none_or(|answer| is_plain_type(self.syntax.text(answer))) {
            self.plain.borrow_mut().insert(node.id());
        }
        let extra = self.captured_by(&functions);
        let carried = self.carried_by(&functions);
        let given = self.given_types(node, function)?;
        let mut functions = functions;
        functions.extend(given.iter().cloned());
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(function));
        let copy = self.copy(node, name, function, values, functions);
        self.from = from;
        if copy.is_ok() && self.answers_owned(function) {
            self.plain.borrow_mut().insert(node.id());
        }
        let copy = copy?;
        for (name, ty) in &given {
            let held = copy.as_ref().and_then(|(copy, _)| {
                let mut generics = copy.generics.iter();
                generics.find(|(held, _)| held == name)
            });
            let (_, held) = held.ok_or_else(|| self.unknown(node))?;
            self.same(node, ty, held)?;
        }
        let Some((copy, signature)) = copy else {
            return self.translated(node, name, function, None);
        };
        let told = extra.iter().all(|(_, ty)| self.is_settled(ty));
        if told && copy.generics.iter().all(|(_, ty)| self.is_settled(ty)) {
            let instance = self.settled_copy(&copy)?;
            return self.translated(node, name, function, Some(instance));
        }
        let own = signature.parameters.len();
        let changed = extra.iter().enumerate();
        let changed = changed.filter(|(_, (name, _))| carried.contains(name));
        let changed: Vec<usize> = changed.map(|(at, _)| own + at).collect();
        let parameters: Option<Vec<Type>> = signature
            .parameters
            .iter()
            .map(|(_, ty)| ty.clone())
            .chain(extra.into_iter().map(|(_, ty)| Some(ty)))
            .collect();
        let lent = self.lent_names(function);
        let mut places = signature.parameters.iter().enumerate();
        let mut lent: Vec<usize> = places
            .by_ref()
            .filter(|(_, (name, _))| lent.contains(name))
            .map(|(at, _)| at)
            .collect();
        lent.extend(changed);
        let mut parameters = parameters.ok_or_else(|| self.unknown(node))?;
        let counts = self.needs_count(function);
        if counts {
            lent.push(parameters.len());
            parameters.push(Type::Int(STATE));
        }
        self.copies.push(copy);
        Ok(Rc::new(Done {
            name: format!("⟬{}⟭", self.copies.len() - 1),
            parameters,
            result: signature.result.unwrap_or(Type::Unit),
            longer: Vec::new(),
            lent,
            counts,
        }))
    }

    fn given_types(&mut self, node: Node<'t>, function: Node<'t>) -> Outcome<Vec<(&'t str, Type)>> {
        let given = self.syntax.form(node).and_then(|form| form.part("given"));
        let Some(given) = given else {
            return Ok(Vec::new());
        };
        let own = function.child_by_field_name("type_parameters");
        let own = own.map_or_else(Vec::new, Syntax::children);
        let names: Vec<&'t str> = own
            .into_iter()
            .filter(|held| held.kind() != "lifetime_parameter")
            .filter_map(|held| held.child_by_field_name("name"))
            .map(|name| self.syntax.text(name))
            .collect();
        let given = Syntax::children(given).into_iter();
        let given: Vec<Node<'t>> = given.filter(|held| held.kind() != "lifetime").collect();
        if names.len() != given.len() {
            return Err(self.unknown(node));
        }
        let mut found = Vec::new();
        for (name, held) in names.into_iter().zip(given) {
            if self.syntax.text(held) != "_" {
                found.push((name, self.ty(held)?));
            }
        }
        Ok(found)
    }

    pub(super) fn is_settled(&self, ty: &Type) -> bool {
        const LATER: &str = "later";
        self.types.kept(ty, LATER).is_some_and(|ty| {
            let mut widths = Vec::new();
            ty.widths(&mut widths);
            !widths.contains(&LATER)
        })
    }

    pub(super) fn settle_copies(
        &mut self,
        from: usize,
        lines: &mut [(usize, String)],
    ) -> Outcome<()> {
        for (at, copy) in self.copies.split_off(from).into_iter().enumerate() {
            let instance = self.settled_copy(&copy)?;
            let done = self.translated(copy.node, copy.name, copy.function, Some(instance))?;
            if !done.longer.is_empty() || done.counts != self.needs_count(copy.function) {
                return Err(self.unknown(copy.node));
            }
            let mark = format!("«⟬{}⟭»", from + at);
            for (_, line) in &mut *lines {
                *line = line.replace(&mark, &defined(&done.name));
            }
        }
        Ok(())
    }

    fn copy(
        &mut self,
        node: Node<'t>,
        name: &'t str,
        function: Node<'t>,
        values: &[Value],
        functions: Vec<(&'t str, Type)>,
    ) -> Outcome<Option<(Copy<'t>, Signature<'t>)>> {
        let mut free = !functions.is_empty();
        let mut generics = functions;
        for (name, bounds) in self.declared(function)? {
            if is_function(&bounds) || generics.iter().any(|(held, _)| *held == name) {
                continue;
            }
            let ty = if self.is_free(&bounds)
                || self.is_view(&bounds)
                || self.own_trait(&bounds).is_some()
            {
                free = true;
                self.types.open()
            } else {
                self.stand_in(function, &bounds)?
            };
            generics.push((name, ty));
        }
        for name in self.behind_dyn(function, values) {
            free = true;
            generics.push((name, self.types.open()));
        }
        if !free {
            return Ok(None);
        }
        let before = std::mem::replace(&mut self.generics, generics.clone());
        let owner = self.owner_type(function)?;
        let owner = std::mem::replace(&mut self.frame.owner, owner);
        let signature = self.signature(function);
        self.generics = before;
        self.frame.owner = owner;
        let signature = signature?;
        for (value, (_, ty)) in values.iter().zip(&signature.parameters) {
            if let Some(ty) = ty {
                self.types.unify(&value.ty, ty);
            }
        }
        let copy = Copy {
            node,
            name,
            function,
            body: signature.body,
            generics,
        };
        Ok(Some((copy, signature)))
    }

    /// The `dyn` types of the parameters that a call gives one other type. A call of the function
    /// then does what it does with a parameter of that type.
    fn behind_dyn(&self, function: Node<'t>, values: &[Value]) -> Vec<&'t str> {
        let mut found: Vec<(&'t str, Type)> = Vec::new();
        let parameters = function.child_by_field_name("parameters");
        let parameters = parameters.map_or_else(Vec::new, Syntax::children);
        if parameters.len() != values.len() {
            return Vec::new();
        }
        for (parameter, value) in parameters.into_iter().zip(values) {
            let ty = parameter.child_by_field_name("type");
            let inner = ty.filter(|ty| ty.kind() == "reference_type");
            let inner = inner.and_then(|ty| ty.child_by_field_name("type"));
            let Some(inner) = inner.filter(|ty| ty.kind() == "dynamic_type") else {
                continue;
            };
            let name = self.syntax.text(inner);
            let changes = ty.is_some_and(|ty| self.syntax.text(ty).contains("mut "));
            let given = self.types.head(&value.ty);
            let strange = changes && matches!(given, Type::Outside(_));
            if !strange && self.own_trait(name.trim_start_matches("dyn ")).is_none() {
                return Vec::new();
            }
            let is_other = match &given {
                Type::Open(_) => false,
                Type::Outside(held) => !held.starts_with("dyn "),
                _ => true,
            };
            let mut same = found.iter().filter(|(held, _)| *held == name);
            if !is_other || same.any(|(_, ty)| *ty != given) {
                return Vec::new();
            }
            found.push((name, given));
        }
        if self.syntax.text(function).matches("dyn ").count() != found.len() {
            return Vec::new();
        }
        found.sort_by_key(|(name, _)| *name);
        found.dedup_by_key(|(name, _)| *name);
        found.into_iter().map(|(name, _)| name).collect()
    }

    fn no_clash(
        &self,
        node: Node<'t>,
        function: Node<'t>,
        body: Node<'t>,
        generics: &[(&'t str, Type)],
    ) -> Outcome<()> {
        let from = self.syntax.module_of(function);
        let mut traits = Vec::new();
        for (_, bounds) in self.declared(function)? {
            traits.extend(self.own_trait_in(&from, &bounds));
        }
        for (name, _) in generics {
            let bounds = name.strip_prefix("dyn ");
            traits.extend(bounds.and_then(|bounds| self.own_trait_in(&from, bounds)));
        }
        let mut shapes = Vec::new();
        for (_, ty) in generics {
            ty.shape_names(&mut shapes);
        }
        match self.clash(function, body, &traits, &shapes) {
            Some(name) => Err(refusal(
                node,
                &format!("the type of this call has a function `{name}` of its own"),
            )),
            None => Ok(()),
        }
    }

    /// A method that `body` calls on a value whose type can be one of `shapes`, when that type has a
    /// function of the name outside `traits`. The code means the one of the trait.
    pub(super) fn clash(
        &self,
        function: Node<'t>,
        body: Node<'t>,
        traits: &[String],
        shapes: &[String],
    ) -> Option<&'t str> {
        let mut called = Vec::new();
        self.syntax.within(body, &mut |form| {
            if let Some(receiver) = form.part("receiver")
                && !self.is_never_generic(function, receiver)
            {
                called.extend(form.part("name").map(|name| self.syntax.text(name)));
            }
        });
        called.into_iter().find(|name| {
            let mut held = shapes
                .iter()
                .flat_map(|shape| self.owned(Some(shape), name));
            held.any(|own| !self.trait_of(own).is_some_and(|own| traits.contains(&own)))
        })
    }

    /// Whether `receiver` is `self` of a plain type, or a parameter of `function` whose type names no
    /// type parameter.
    fn is_never_generic(&self, function: Node<'t>, receiver: Node<'t>) -> bool {
        let Ok(declared) = self.declared(function) else {
            return false;
        };
        let generic = |ty: &str| {
            ty.contains("impl ")
                || words_of(ty)
                    .any(|word| word == "Self" || declared.iter().any(|(own, _)| *own == word))
        };
        match receiver.kind() {
            "self" => self.owner(function).is_some_and(|owner| {
                let name = words_of(self.syntax.text(owner)).next();
                name.is_some_and(|name| !generic(name))
            }),
            "identifier" => {
                let name = self.syntax.text(receiver);
                let parameters = function.child_by_field_name("parameters");
                let parameters = parameters.map_or_else(Vec::new, Syntax::children);
                let own = parameters.into_iter().find(|parameter| {
                    let pattern = parameter.child_by_field_name("pattern");
                    pattern.is_some_and(|pattern| self.syntax.text(pattern) == name)
                });
                let ty = own.and_then(|own| own.child_by_field_name("type"));
                let body = function.child_by_field_name("body");
                let again = |held| binds(self.syntax, held, name);
                ty.is_some_and(|ty| !generic(self.syntax.text(ty)))
                    && body.is_some_and(|body| !any_in(body, &again))
            }
            _ => false,
        }
    }

    pub(super) fn trait_of(&self, function: Node<'t>) -> Option<String> {
        let form = self.syntax.form(self.around(function)?)?;
        let name = self.syntax.text(form.part("trait")?);
        Some(name.rsplit("::").next().unwrap_or(name).to_string())
    }

    fn settled_copy(&mut self, copy: &Copy<'t>) -> Outcome<Instance<'t>> {
        let mut generics = Vec::new();
        for (name, ty) in &copy.generics {
            self.fill_type(ty, name);
            let ty = self.types.kept(ty, self.integer).ok_or_else(|| {
                refusal(
                    copy.node,
                    &format!("formal cannot tell the type `{name}` of this call"),
                )
            })?;
            generics.push((*name, ty));
        }
        self.no_clash(copy.node, copy.function, copy.body, &generics)?;
        Ok(self.numbered(copy.function, generics))
    }

    pub(super) fn numbered(
        &mut self,
        function: Node<'t>,
        generics: Vec<(&'t str, Type)>,
    ) -> Instance<'t> {
        let known = self
            .instances
            .iter()
            .position(|(held, types)| *held == function.id() && *types == generics);
        let at = known.unwrap_or_else(|| {
            self.instances.push((function.id(), generics.clone()));
            self.instances.len() - 1
        });
        Instance { at, generics }
    }

    pub(super) fn is_applied(&self, node: Node<'t>) -> bool {
        let form = self.syntax.form(node);
        form.is_some_and(|form| form.kind == "applied")
    }

    pub(super) fn named_type(&mut self, node: Node<'t>) -> Outcome<Type> {
        if self.is_applied(node) {
            self.ty(node)
        } else {
            self.known(node, self.syntax.text(node))
        }
    }

    pub(super) fn applied_type(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Type> {
        let (Some(name), Some(arguments)) = (form.part("name"), form.part("arguments")) else {
            return Err(self.unknown(node));
        };
        let text = self.syntax.text(name);
        if !self.look(&["record", "choice"], text).is_empty() {
            let given = self.without_constants(text, Syntax::children(arguments));
            let mut types = Vec::new();
            for argument in given {
                types.push(self.ty(argument)?);
            }
            let ty = self.known(node, text)?;
            let Type::Shape(shape) = &ty else {
                return Err(self.unknown(node));
            };
            if types.len() < shape.arguments.len() {
                self.defaults(text, &shape.parameters, &mut types)?;
            }
            if shape.arguments.len() != types.len() {
                return Err(self.unknown(node));
            }
            for (open, ty) in shape.arguments.iter().zip(&types) {
                self.same(node, open, ty)?;
            }
            return Ok(ty);
        }
        if self.is_range(text)
            && let [item] = Syntax::children(arguments).as_slice()
        {
            let item = self.ty(*item)?;
            return self.range_of(node, &item);
        }
        let found = self.look(&["shortened"], text);
        let [own] = found.as_slice() else {
            return Err(self.unknown(node));
        };
        let alias = self.syntax.form(*own).ok_or_else(|| self.unknown(node))?;
        let (Some(ty), Some(names)) = (alias.part("type"), alias.part("generic")) else {
            return Err(self.unknown(node));
        };
        if let Some(why) = self.syntax.altered(self.syntax.text(name), *own) {
            return Err(refusal(node, &why));
        }
        let part = |name: Node<'t>, part: &str| name.child_by_field_name(part);
        let names = Syntax::children(names);
        let name_of = |name: &Node<'t>| self.syntax.text(part(*name, "name").unwrap_or(*name));
        let texts: Vec<&'t str> = names.iter().map(name_of).collect();
        let mut held = Vec::new();
        for argument in Syntax::children(arguments) {
            held.push(self.ty(argument)?);
        }
        let more = names.iter().skip(held.len());
        let more: Option<Vec<Node<'t>>> = more.map(|name| part(*name, "default_type")).collect();
        let depth = self.open.len();
        let known = names.len() >= held.len() && !self.open.iter().any(|open| open == "shortened");
        let more = more.filter(|_| known).ok_or_else(|| self.unknown(node))?;
        self.open.push("shortened".to_string());
        let generics = texts.iter().copied().zip(held).collect();
        let generics = std::mem::replace(&mut self.generics, generics);
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(*own));
        let mut defaults = Vec::new();
        for default in &more {
            defaults.push(self.ty(*default));
        }
        let given = texts.len() - more.len();
        let defaults: Outcome<Vec<Type>> = defaults.into_iter().collect();
        let ty = defaults.and_then(|defaults| {
            self.generics
                .extend(texts[given..].iter().copied().zip(defaults));
            self.ty(ty)
        });
        self.from = from;
        self.generics = generics;
        self.open.truncate(depth);
        ty
    }

    /// The parameters of the one type that `name` stands for.
    fn parameters_of(&self, name: &str) -> Vec<Node<'t>> {
        let [own] = self.look(&["record", "choice"], name)[..] else {
            return Vec::new();
        };
        let held = own.child_by_field_name("type_parameters");
        let held = held.map_or_else(Vec::new, Syntax::children).into_iter();
        held.filter(|held| held.kind() != "lifetime_parameter")
            .collect()
    }

    /// The arguments that are types. The model of a type with a constant holds it for each value of
    /// the constant, so an `impl` for one value would answer for the others. Then nothing changes.
    fn without_constants(&self, name: &str, arguments: Vec<Node<'t>>) -> Vec<Node<'t>> {
        let is_constant = |held: &Node<'t>| held.kind() == "const_parameter";
        let parameters = self.parameters_of(name);
        if !self.reach.open || !parameters.iter().any(is_constant) {
            return arguments;
        }
        let last = name.rsplit("::").next().unwrap_or(name).trim();
        let places: Vec<bool> = parameters.iter().map(is_constant).collect();
        let apart = self.syntax.every("owner").any(|owner| {
            let form = self.syntax.form(owner);
            let named = form.and_then(|form| form.part("name"));
            let whole = form.and_then(|form| form.part("whole"));
            let held = whole.and_then(|whole| whole.child_by_field_name("type_arguments"));
            let same = named.is_some_and(|held| {
                let held = self.syntax.text(held);
                held.rsplit("::").next() == Some(last)
            });
            let own = owner.child_by_field_name("type_parameters");
            let own: Vec<&str> = own.map_or_else(Vec::new, |own| {
                let own = Syntax::children(own).into_iter().filter(is_constant);
                let own = own.filter_map(|held| held.child_by_field_name("name"));
                own.map(|held| self.syntax.text(held)).collect()
            });
            let held = held.map_or_else(Vec::new, Syntax::children);
            let held = held.into_iter().filter(|held| held.kind() != "lifetime");
            let mut held = held.zip(&places).filter(|(_, constant)| **constant);
            same && held.any(|(held, _)| !own.contains(&self.syntax.text(held)))
        });
        if apart {
            return arguments;
        }
        let given = arguments
            .into_iter()
            .filter(|held| held.kind() != "lifetime");
        let mut places = places.into_iter();
        given.filter(|_| !places.next().unwrap_or(false)).collect()
    }

    /// The types that `name` gives to the parameters that nobody names.
    fn defaults(&mut self, name: &str, names: &[String], types: &mut Vec<Type>) -> Outcome<()> {
        let parameters = self.parameters_of(name);
        let Some(first) = parameters.first() else {
            return Ok(());
        };
        let held = parameters
            .iter()
            .filter(|held| held.kind() != "const_parameter");
        let held: Vec<Node<'t>> = held.copied().collect();
        if held.len() != names.len() {
            return Ok(());
        }
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(*first));
        let name_of = |held: &Node<'t>| {
            let name = held.child_by_field_name("name").unwrap_or(*held);
            self.syntax.text(name)
        };
        let words: Vec<&'t str> = held.iter().map(name_of).collect();
        let before = words.into_iter().zip(types.iter().cloned()).collect();
        let generics = std::mem::replace(&mut self.generics, before);
        let mut found = Ok(());
        for held in held.iter().skip(types.len()) {
            let Some(default) = held.child_by_field_name("default_type") else {
                break;
            };
            match self.ty(default) {
                Ok(ty) => {
                    self.generics.push((name_of(held), ty.clone()));
                    types.push(ty);
                }
                Err(why) => {
                    found = Err(why);
                    break;
                }
            }
        }
        self.generics = generics;
        self.from = from;
        found
    }

    pub(super) fn linked(&mut self, node: Node<'t>, name: &str) -> Outcome<Type> {
        let mut above = node.parent();
        while let Some(held) = above {
            for child in Syntax::children(held) {
                if let Some(form) = self.syntax.form(child)
                    && form.kind == "linked"
                    && form
                        .part("name")
                        .is_some_and(|own| self.syntax.text(own) == name)
                {
                    let ty = form.part("type").ok_or_else(|| self.unknown(node))?;
                    if ty.start_byte() <= node.start_byte() && node.end_byte() <= ty.end_byte() {
                        return Err(self.unknown(node));
                    }
                    return self.ty(ty);
                }
            }
            above = held.parent();
        }
        let whole = self.syntax.text(self.syntax.root);
        match self.frame.owner.clone() {
            Some(owner) if name == "Owned" && self.checked() && !whole.contains("type Owned") => {
                Ok(owner)
            }
            _ => Err(self.unknown(node)),
        }
    }

    pub(super) fn array(&mut self, node: Node<'t>, item: Type, length: Node<'t>) -> Outcome<Type> {
        match self
            .exact(length)
            .and_then(|size| usize::try_from(size).ok())
        {
            Some(size) => Ok(Type::Array(Box::new(item), size)),
            None => Err(self.unknown(node)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::split;

    #[test]
    fn a_list_of_bounds_is_split_only_at_its_own_commas() {
        assert_eq!(
            split("T: Fn(u8, u8), U: AsRef<[(u8, u8)]>,", ','),
            ["T: Fn(u8, u8)", "U: AsRef<[(u8, u8)]>"]
        );
    }
}
