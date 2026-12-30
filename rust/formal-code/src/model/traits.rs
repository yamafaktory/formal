//! A function of a trait: the one written for a type, or the one that the trait gives by default.

use tree_sitter::Node;

use super::{
    generic::Instance,
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        width_of,
    },
};

fn in_a_trait(node: Node<'_>) -> bool {
    let mut around = std::iter::successors(Some(node), Node::parent);
    around.any(|above| above.kind() == "trait_item")
}

impl<'t> Translator<'_, 't> {
    pub(super) fn default_of(&self, function: Node<'t>) -> Option<&'t str> {
        let mut above = function.parent();
        while let Some(node) = above {
            match self.syntax.form(node) {
                Some(form) if form.setting("is") == Some("trait") => {
                    return form.part("name").map(|name| self.syntax.text(name));
                }
                Some(form) if matches!(form.kind, "function" | "owner") => return None,
                _ => {}
            }
            above = node.parent();
        }
        None
    }

    /// The constant `name` of the type that the type parameter `word` stands for, or of `Self`. The
    /// `impl` for that type holds it, or the trait gives it by default. When no file here holds the
    /// type, its value is unknown.
    pub(super) fn constant_of_type(
        &mut self,
        node: Node<'t>,
        word: &str,
        name: &'t str,
    ) -> Outcome<Option<Value>> {
        let given = self.generics.iter().find(|(held, _)| *held == word);
        let given = given.map(|(_, ty)| ty.clone());
        let own = || self.frame.owner.clone();
        let is_self = self.language.setting("self") == Some(word);
        let Some(ty) = given.or_else(|| is_self.then(own).flatten()) else {
            return Ok(None);
        };
        let head = self.types.head(&ty);
        if matches!(head, Type::Open(_) | Type::Never) {
            return Ok(None);
        }
        let holder = Value {
            text: String::new(),
            ty: ty.clone(),
        };
        if let Some(owner) = self.outer_owner(node, &holder)? {
            if !self.reach.open {
                return Ok(None);
            }
            let whole = format!("{owner}::{name}");
            return self.asked(node, whole, &[], None, false).map(Some);
        }
        let mut own = Vec::new();
        let mut given = Vec::new();
        for constant in self.syntax.named("constant", name) {
            if let Some(held) = self.default_of(constant) {
                let types = self.types_of(held);
                let mut types = types.into_iter().filter_map(|(_, ty)| ty.ok());
                if types.any(|ty| self.types.head(&ty) == head) {
                    given.push(constant);
                }
            } else if self.is_blanket(constant) {
                return Ok(None);
            } else if let Some(owner) = self.owner(constant) {
                let from = std::mem::replace(&mut self.from, self.syntax.module_of(constant));
                let owner = self.ty(owner);
                self.from = from;
                if self.types.head(&owner?) == head {
                    own.push(constant);
                }
            }
        }
        let found = if own.is_empty() { given } else { own };
        let [constant] = found.as_slice() else {
            return Ok(None);
        };
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(*constant));
        let generics = std::mem::take(&mut self.generics);
        let before = self.frame.owner.replace(ty);
        let value = self.constant_value(node, name, *constant);
        self.frame.owner = before;
        self.generics = generics;
        self.from = from;
        value.map(Some)
    }

    pub(super) fn is_blanket(&self, function: Node<'t>) -> bool {
        let around = self
            .around(function)
            .and_then(|held| self.syntax.form(held));
        around.is_some_and(|form| form.setting("is") == Some("blanket"))
    }

    fn owners(&self, node: Node<'t>, found: &mut Vec<(&'t str, Node<'t>)>) {
        if let Some(form) = self.syntax.form(node)
            && form.kind == "owner"
            && form.setting("is") != Some("blanket")
            && let (Some(held), Some(name)) = (form.part("trait"), form.part("name"))
        {
            let held = self.syntax.text(held);
            found.push((held.rsplit("::").next().unwrap_or(held), name));
        }
        for child in Syntax::children(node) {
            self.owners(child, found);
        }
    }

    fn types_of(&mut self, wanted: &str) -> Vec<(Node<'t>, Outcome<Type>)> {
        let mut found = Vec::new();
        self.owners(self.syntax.root, &mut found);
        let mut types = Vec::new();
        for (held, name) in found {
            if held != wanted {
                continue;
            }
            let from = std::mem::replace(&mut self.from, self.syntax.module_of(name));
            let whole = match name.parent() {
                Some(whole)
                    if whole.kind() == "generic_type" && !self.declares(self.syntax.text(name)) =>
                {
                    whole
                }
                _ => name,
            };
            let ty = self.ty(whole);
            self.from = from;
            types.push((name, ty));
        }
        types
    }

    pub(super) fn chosen_self(&mut self, node: Node<'t>) -> Outcome<Option<Type>> {
        let Some(name) = self.default_of(node) else {
            return Ok(None);
        };
        self.first_of(node, "Self", name).map(Some)
    }

    pub(super) fn first_of(&mut self, node: Node<'t>, name: &str, held: &str) -> Outcome<Type> {
        let types = self.types_of(held).into_iter();
        let mut types: Vec<_> = types.filter_map(|(at, ty)| Some((at, ty.ok()?))).collect();
        if self.reach.open {
            let around = self.owner(node).map(|owner| self.syntax.text(owner));
            types.retain(|(at, _)| Some(self.syntax.text(*at)) != around);
        }
        if let Some(body) = node.child_by_field_name("body") {
            let traits = [held.rsplit("::").next().unwrap_or(held).to_string()];
            let clashes = |ty: &Type| {
                let mut shapes = Vec::new();
                ty.shape_names(&mut shapes);
                self.clash(node, body, &traits, &shapes).is_some()
            };
            if self.reach.open || types.iter().any(|(_, ty)| !clashes(ty)) {
                types.retain(|(_, ty)| !clashes(ty));
            }
        }
        let Some((at, ty)) = types.first() else {
            if let Some(ty) = self.stands_outside(held) {
                return Ok(ty);
            }
            return Err(refusal(
                node,
                &format!("formal finds no type in this code that `{held}` is written for"),
            ));
        };
        let text = self.syntax.text(*at);
        self.chosen.push(format!("{name} = {text}"));
        Ok(ty.clone())
    }

    /// The one of `functions` that no trait gives, when the call at `node` can mean only that one. The
    /// language takes it first when each of them receives the value in the same way. A default
    /// function of a trait counts too, because the type can have it.
    pub(super) fn without_traits(
        &self,
        node: Node<'t>,
        name: &str,
        mut functions: Vec<Node<'t>>,
    ) -> Vec<Node<'t>> {
        let taken = |function: &Node<'t>| {
            let list = function.child_by_field_name("parameters");
            let first = list.and_then(|list| list.named_child(0));
            first.map(|first| self.syntax.text(first))
        };
        let of_trait = |held: &Node<'t>| held.parent().is_some_and(|body| in_a_trait(body));
        if let [only] = functions.as_slice()
            && taken(only).is_some_and(|taken| taken.starts_with('&') && taken.contains("mut "))
        {
            let only = *only;
            let every = self.syntax.named("function", name).into_iter();
            functions.extend(every.filter(|held| {
                of_trait(held) && taken(held).is_some_and(|held| Some(held) != taken(&only))
            }));
        }
        if functions.len() < 2 || in_a_trait(node) {
            return functions;
        }
        let mut own = functions
            .iter()
            .filter(|held| self.trait_of(**held).is_none() && !of_trait(held));
        let same = functions
            .windows(2)
            .all(|two| taken(&two[0]) == taken(&two[1]));
        match (own.next(), own.next()) {
            (Some(only), None) if same => vec![*only],
            _ => functions,
        }
    }

    pub(super) fn of_trait(
        &mut self,
        node: Node<'t>,
        ty: &Type,
        name: &str,
    ) -> Outcome<Option<(Node<'t>, bool)>> {
        self.written_for(node, ty, name, None)
    }

    /// The type parameters of the `impl` around `function`, each with a type that is still open.
    fn open_types(&mut self, function: Node<'t>) -> Vec<(&'t str, Type)> {
        let around = self.around(function);
        let list = around.and_then(|held| held.child_by_field_name("type_parameters"));
        let mut found = Vec::new();
        for held in list.map_or_else(Vec::new, Syntax::children) {
            if held.kind() == "type_parameter"
                && let Some(name) = held.child_by_field_name("name")
            {
                found.push((self.syntax.text(name), self.types.open()));
            }
        }
        found
    }

    fn written_for(
        &mut self,
        node: Node<'t>,
        ty: &Type,
        name: &str,
        traits: Option<&[String]>,
    ) -> Outcome<Option<(Node<'t>, bool)>> {
        let head = self.types.head(ty);
        if !self.syntax.has_modules() || matches!(head, Type::Open(_) | Type::Never) {
            return Ok(None);
        }
        let plain = self.types.name(ty).is_none();
        let wanted = |held: Option<&str>| {
            traits.is_none_or(|traits| traits.iter().any(|name| Some(name.as_str()) == held))
        };
        let mut own = Vec::new();
        let mut given = Vec::new();
        for function in self.syntax.named("function", name) {
            let default = self.default_of(function);
            let around = default.map(str::to_string);
            if !wanted(around.or_else(|| self.trait_of(function)).as_deref()) {
                continue;
            }
            if let Some(held) = default {
                let types = self.types_of(held);
                let is =
                    |ty: &Outcome<Type>| ty.as_ref().is_ok_and(|ty| self.types.head(ty) == head);
                let may = |(at, ty): &(Node<'t>, Outcome<Type>)| match ty {
                    Ok(ty) => self.can_meet(ty, &head),
                    Err(_) => !self.declares(self.syntax.text(*at)),
                };
                if types.iter().any(|(_, ty)| is(ty)) {
                    given.push((function, true));
                } else if plain && types.iter().any(may) {
                    return Err(refusal(
                        node,
                        &format!("formal cannot tell whether this is the `{name}` of the code"),
                    ));
                }
            } else if self.is_blanket(function) {
                return Err(refusal(
                    node,
                    &format!("`{name}` is written for every type that a bound allows"),
                ));
            } else if (plain || traits.is_some())
                && let Some(owner) = self.owner(function)
            {
                let from = std::mem::replace(&mut self.from, self.syntax.module_of(function));
                let whole = self.around(function);
                let whole = whole.and_then(|held| held.child_by_field_name("type"));
                let named = self.declares(self.syntax.text(owner));
                let own_types = self.open_types(function);
                let generic = !own_types.is_empty();
                let kept = self.generics.len();
                self.generics.extend(own_types);
                let owner = self.ty(whole.unwrap_or(owner));
                self.generics.truncate(kept);
                self.from = from;
                match owner {
                    Ok(owner) if generic => {
                        if self.types.clone().unify(&owner, ty) {
                            own.push((function, false));
                        }
                    }
                    Ok(owner) if self.types.head(&owner) == head => own.push((function, false)),
                    Ok(owner) if plain && self.can_meet(&owner, &head) => {
                        return Err(refusal(
                            node,
                            &format!("formal cannot tell whether this is the `{name}` of the code"),
                        ));
                    }
                    Err(why) if !named => return Err(why),
                    _ => {}
                }
            } else if (plain || traits.is_some())
                && self.owner(function).is_none()
                && Syntax::is_in_trait(function)
            {
                return Err(self.unknown(function));
            }
        }
        let found = if own.is_empty() { given } else { own };
        match found.as_slice() {
            [] => Ok(None),
            _ if plain && traits.is_none() && self.syntax.language.has_in_library(name) => {
                Err(refusal(
                    node,
                    &format!("the library of the language may have a `{name}` of its own"),
                ))
            }
            [only] => Ok(Some(*only)),
            _ => Err(refusal(
                node,
                &format!("formal needs one plain function `{name}` in this file"),
            )),
        }
    }

    /// Whether a method for `owner` can be the one that a value of the type `held` gets.
    fn can_meet(&self, owner: &Type, held: &Type) -> bool {
        let mut open = Vec::new();
        self.types.unknowns(owner, &mut open);
        self.types.unknowns(held, &mut open);
        let owner = self.types.head(owner);
        match (&owner, held) {
            (Type::List(a) | Type::Array(a, _), Type::List(b) | Type::Array(b, _)) => {
                !open.is_empty() || self.types.head(a) == self.types.head(b)
            }
            _ => {
                !open.is_empty()
                    && (matches!(owner, Type::Open(_))
                        || std::mem::discriminant(&owner) == std::mem::discriminant(held))
            }
        }
    }

    /// The type that a path like `T`, `u8`, `Trait` or `<T as Trait>` names, and the traits of the
    /// file that can hold a function called through it.
    fn path_type(
        &mut self,
        path: Node<'t>,
        held: Option<Node<'t>>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<(Type, Option<Vec<String>>)>> {
        let text = self.syntax.text(path);
        if let Some(held) = held {
            let held = self.own_trait_in(&self.from, self.syntax.text(held));
            let held = held.ok_or_else(|| self.unknown(path))?;
            return Ok(Some((self.ty(path)?, Some(vec![held]))));
        }
        let generic = self.generics.iter().find(|(held, _)| *held == text);
        if let Some((_, ty)) = generic.cloned() {
            let around = std::iter::successors(path.parent(), Node::parent);
            let mut functions = around.filter(|held| held.kind() == "function_item");
            let Some(function) = functions.next() else {
                return Ok(None);
            };
            if self.language.setting("self") == Some(text) {
                let held = self.default_of(function).map(str::to_string);
                return Ok(Some((ty, held.map(|held| vec![held]))));
            }
            let declared = self.declared(function)?;
            let bounds = declared.iter().filter(|(held, _)| *held == text);
            let traits = bounds
                .flat_map(|(_, bounds)| bounds.split('+'))
                .filter_map(|bound| self.own_trait_in(&self.from, bound))
                .collect();
            return Ok(Some((ty, Some(traits))));
        }
        if let Some(width) = width_of(text) {
            return Ok(Some((Type::Int(width.name), None)));
        }
        let own = self.language.setting("self") == Some(text);
        if own || !self.look(&["record", "choice"], text).is_empty() {
            let ty = self.known(path, text)?;
            let held = self.types.name(&ty).is_some() && self.holds(&ty, name);
            return Ok((!held).then_some((ty, None)));
        }
        let Some(held) = self.own_trait_in(&self.from, text) else {
            return Ok(None);
        };
        let Some(function) = self.of_own_trait(&held, name) else {
            return Ok(None);
        };
        if !Self::takes_itself(function) {
            let ty = self.wanted_of(path, function)?;
            return Ok(ty.map(|ty| (ty, Some(vec![held]))));
        }
        let Some(first) = arguments.first() else {
            return Ok(None);
        };
        let lent = (first.kind() == "reference_expression").then_some(first);
        let first = lent.and_then(|lent| lent.child_by_field_name("value"));
        let first = &first.unwrap_or(arguments[0]);
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let ty = self.value(*first)?.ty;
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        Ok(Some((ty, Some(vec![held]))))
    }

    /// The function `name` that the trait `held` declares, with a body or without one.
    fn of_own_trait(&self, held: &str, name: &str) -> Option<Node<'t>> {
        let found = self.syntax.items(&["unlike"], &self.from, held);
        let body = found.first()?.child_by_field_name("body")?;
        Syntax::children(body).into_iter().find(|function| {
            let own = function.child_by_field_name("name");
            function.kind().starts_with("function")
                && own.map(|own| self.syntax.text(own)) == Some(name)
        })
    }

    /// The type whose `function` the path calls, when only the place of the answer tells it.
    fn wanted_of(&mut self, path: Node<'t>, function: Node<'t>) -> Outcome<Option<Type>> {
        let Some(gives) = function.child_by_field_name("return_type") else {
            return Ok(None);
        };
        let call = std::iter::successors(path.parent(), Node::parent);
        let mut calls = call.filter(|held| held.kind() == "call_expression");
        let Some(call) = calls.next() else {
            return Ok(None);
        };
        let gives = self.syntax.text(gives);
        let part = match gives.split_once('<') {
            None if gives == "Self" => 0,
            Some((whole, inner)) if inner.trim_start().starts_with("Self") => {
                match whole.rsplit("::").next() {
                    Some("Option") => 1,
                    Some("Result") => 2,
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        };
        let aim = self.aim_at(call, true)?;
        let aim = aim.map(|aim| self.types.head(&aim));
        Ok(match (part, aim) {
            (0, aim) => aim,
            (1, Some(Type::Option(inner))) | (2, Some(Type::Result(inner, _))) => Some(*inner),
            _ => None,
        }
        .filter(|ty| !matches!(self.types.head(ty), Type::Open(_))))
    }

    fn takes_itself(function: Node<'t>) -> bool {
        let parameters = function.child_by_field_name("parameters");
        let own = parameters.map_or_else(Vec::new, Syntax::children);
        own.first()
            .is_some_and(|own| own.kind() == "self_parameter")
    }

    pub(super) fn of_written_type(
        &mut self,
        node: Node<'t>,
        path: Node<'t>,
        name: &'t str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let held = self.syntax.form(node).and_then(|form| form.part("trait"));
        let written = !self.syntax.named("function", name).is_empty();
        if held.is_none() && !written || !self.syntax.has_modules() {
            return Ok(None);
        }
        let Some((ty, traits)) = self.path_type(path, held, name, arguments)? else {
            return Ok(None);
        };
        let found = self.written_for(node, &ty, name, traits.as_deref())?;
        let Some((function, default)) = found else {
            return match held {
                Some(_) => Err(self.unknown(node)),
                None => Ok(None),
            };
        };
        let mut all = arguments.to_vec();
        let lent = self.inner_arguments(node, &mut all)?;
        let values = self.values(&all)?;
        let done = if default {
            let instance = self.with_self(function, &ty)?;
            self.translated(node, name, function, Some(instance))?
        } else {
            self.copied_for(node, name, function, &values, Vec::new())?
        };
        self.run(node, &done, &all, values, &lent, 0).map(Some)
    }

    pub(super) fn own_method(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        let syntax = self.syntax;
        let Some(form) = syntax.own_call(node).filter(|_| self.checked()) else {
            return Ok(None);
        };
        let (Some(receiver), Some(name)) = (form.part("receiver"), form.part("name")) else {
            return Ok(None);
        };
        let name = syntax.text(name);
        let functions = syntax.named("function", name);
        if !functions
            .iter()
            .any(|function| self.owner(*function).is_some())
        {
            return Ok(None);
        }
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let ty = self.value(receiver)?.ty;
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        let owner = self.types.name(&ty);
        let own = self.owned(owner.as_deref(), name);
        let ([function], Some(_)) = (own.as_slice(), owner) else {
            return Ok(None);
        };
        let followed = syntax.form(node).is_some_and(|form| form.kind == "update");
        if !followed && self.lent_names(*function).contains(&"self") {
            return Err(self.unknown(node));
        }
        self.call(node, form).map(Some)
    }

    pub(super) fn with_self(&mut self, function: Node<'t>, ty: &Type) -> Outcome<Instance<'t>> {
        let ty = self
            .types
            .kept(ty, self.integer)
            .ok_or_else(|| self.unknown(function))?;
        Ok(self.numbered(function, vec![("Self", ty)]))
    }

    pub(super) fn call_of_trait(
        &mut self,
        node: Node<'t>,
        name: &'t str,
        receiver: Node<'t>,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let functions = self.syntax.named("function", name);
        let written = functions.into_iter().any(|function| {
            let owner = self.owner(function).map(|owner| self.syntax.text(owner));
            self.default_of(function).is_some()
                || owner.is_some_and(|owner| self.declaration(owner).is_empty())
        });
        if !written || !self.syntax.has_modules() {
            return Ok(None);
        }
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let own = self.value(receiver)?;
        let named = self.types.name(&own.ty).is_some();
        let found = if named && self.holds(&own.ty, name) {
            None
        } else {
            self.of_trait(node, &own.ty, name)?
        };
        let Some((function, default)) = found else {
            self.frame.lines.truncate(lines);
            self.fresh = fresh;
            return Ok(None);
        };
        let mut all = vec![receiver];
        all.extend(arguments);
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        let lent = self.inner_arguments(node, &mut all)?;
        let values = self.values(&all)?;
        let instance = if default {
            Some(self.with_self(function, &own.ty)?)
        } else {
            None
        };
        let done = match instance {
            Some(instance) => self.translated(node, name, function, Some(instance))?,
            None => self.copied_for(node, name, function, &values, Vec::new())?,
        };
        self.run(node, &done, &all, values, &lent, 0).map(Some)
    }
}
