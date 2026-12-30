//! How formal finds a function by its name, and turns it into a Lean definition.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    Refusal,
    generic::Instance,
    helpers::is_followed,
    late::NO_TURN,
    lean::{
        Definition,
        defined,
        escaped,
    },
    lent::Done,
    memory::NO_DEFAULT,
    modules::{
        BURIED,
        body_of,
    },
    outside::{
        COUNT,
        STATE,
    },
    shared::is_label,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Frame,
        Held,
        Outcome,
        Signature,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

fn endless(node: Node<'_>, name: &str) -> Refusal {
    refusal(
        node,
        &format!("`{name}` calls itself, and formal cannot show that it ends"),
    )
}

const PLACES: [&str; 8] = [
    "first'", "second'", "third'", "fourth'", "fifth'", "sixth'", "seventh'", "eighth'",
];

fn held_function<'t>((name, ty): &(&'t str, Type)) -> Held<'t> {
    Held {
        name,
        ty: ty.clone(),
        text: "()".to_string(),
        fixed: true,
    }
}

/// The places of the parameters that a function gives back, in the order of its answer. The counter
/// is the last one.
fn given_back(settled: &[(String, Type)], lent: &[&str], carried: Vec<String>) -> Vec<usize> {
    let own = lent.iter().filter(|name| **name != COUNT);
    let own = own.map(|name| escaped(name)).chain(carried);
    let count = lent.contains(&COUNT).then(|| COUNT.to_string());
    own.chain(count)
        .filter_map(|name| settled.iter().position(|(held, _)| *held == name))
        .collect()
}

impl<'t> Translator<'_, 't> {
    pub(super) fn whole(&self, function: Node<'t>, name: &str) -> String {
        match self.owner(function) {
            Some(owner) => {
                let owner = self
                    .syntax
                    .text(owner)
                    .replace('[', "list_")
                    .replace(']', "");
                let plain = |letter: char| letter.is_alphanumeric() || letter == '_';
                format!("{}.{name}", owner.replace(|letter| !plain(letter), "_"))
            }
            None => match self.default_of(function) {
                Some(owner) => format!("{owner}.{name}"),
                None => name.to_string(),
            },
        }
    }

    fn changes(&self, body: Node<'t>, parameters: &[(&'t str, Option<Type>)]) -> Vec<&'t str> {
        let hoists = self.hoists();
        let mut set: Vec<&'t str> = parameters.iter().map(|(name, _)| *name).collect();
        let mut changed: Vec<&'t str> = Vec::new();
        self.syntax.within(body, &mut |form| {
            changed.extend(self.lends(form));
            let looped = hoists && form.kind == "each";
            let names = if looped {
                self.looped_names(form)
            } else {
                self.assigned(form)
            };
            for name in names {
                if (looped || form.kind == "assign" && hoists) && !set.contains(&name) {
                    set.push(name);
                } else {
                    changed.push(name);
                }
            }
        });
        changed
    }

    fn looped_names(&self, form: &Form<'t>) -> Vec<&'t str> {
        let names = form.part("name").into_iter().chain(form.part("index"));
        let mut found: Vec<&'t str> = names.map(|name| self.syntax.text(name)).collect();
        if let Some(pattern) = form.part("pattern") {
            self.leaves(pattern, &mut found);
        }
        found
    }

    fn locals(&self, body: Node<'t>) -> Vec<&'t str> {
        let mut found = Vec::new();
        if self.hoists() {
            self.syntax.within(body, &mut |form| {
                found.extend(self.assigned(form));
                if matches!(form.kind, "each" | "bind") {
                    found.extend(self.looped_names(form));
                }
            });
        }
        found
    }

    pub(super) fn hoists(&self) -> bool {
        self.language.setting("scope") == Some("function")
    }

    pub(super) fn assigned(&self, form: &Form<'t>) -> Vec<&'t str> {
        let mut names = Vec::new();
        if matches!(form.kind, "assign" | "update" | "writes") {
            let name = form.part("name");
            let label = |name: &Node<'t>| {
                name.parent()
                    .is_some_and(|above| is_label(self.syntax, above))
            };
            names.extend(
                name.filter(|name| !label(name))
                    .map(|name| self.syntax.text(name)),
            );
            if let Some(pattern) = form.part("pattern") {
                self.leaves(pattern, &mut names);
            }
            let mut place = form.part("place");
            while let Some(node) = place.map(|node| self.syntax.plain(node)) {
                let Some(form) = self.syntax.form(node) else {
                    break;
                };
                if form.kind == "name" {
                    names.push(self.syntax.text(node));
                }
                place = form.part("value");
            }
        }
        names
    }

    pub(super) fn every_name(&self, node: Node<'t>, names: &mut Vec<&'t str>) {
        if node.kind() == "identifier" {
            names.push(self.syntax.text(node));
        }
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            self.every_name(child, names);
        }
    }

    /// The names that a pattern gives to the fields it lists without a pattern of their own.
    pub(super) fn short_entries(&self, node: Node<'t>, names: &mut Vec<&'t str>) {
        if let Some(form) = self.syntax.form(node)
            && form.kind == "entry"
            && form.part("value").is_none()
            && let Some(name) = form.part("name")
            && !names.contains(&self.syntax.text(name))
        {
            names.push(self.syntax.text(name));
        }
        for child in Syntax::children(node) {
            self.short_entries(child, names);
        }
    }

    pub(super) fn leaves(&self, node: Node<'t>, names: &mut Vec<&'t str>) {
        if self
            .syntax
            .form(node)
            .is_some_and(|form| form.kind == "name")
        {
            names.push(self.syntax.text(node));
        }
        for child in Syntax::children(node) {
            self.leaves(child, names);
        }
    }

    pub(super) fn defines(&self, name: &str) -> bool {
        !self.look(&["constant"], name).is_empty()
    }

    pub(super) fn functions(&self, name: &str) -> Vec<Node<'t>> {
        self.look(&["function"], name)
    }

    pub(super) fn look(&self, kinds: &[&str], name: &str) -> Vec<Node<'t>> {
        if self.syntax.has_modules() {
            self.syntax.items(kinds, &self.from, name)
        } else {
            let found = kinds.iter().flat_map(|kind| self.syntax.named(kind, name));
            found.collect()
        }
    }

    pub(super) fn settled_home(&mut self, node: Node<'t>, name: &str) -> Outcome<()> {
        let home = *self.homes.entry(name.to_string()).or_insert(node.id());
        if home == node.id() {
            Ok(())
        } else {
            if !name.ends_with(' ') {
                let twin = (name.to_string(), node.start_byte());
                self.reach.twins.borrow_mut().insert(twin);
            }
            Err(refusal(
                node,
                &format!("formal cannot put two things named `{name}` in one model"),
            ))
        }
    }

    pub(super) fn absent(&self, node: Node<'t>, name: &str) -> Option<String> {
        let named = |part: &str| {
            node.child_by_field_name(part)
                .is_some_and(|held| self.syntax.text(held) == name)
        };
        if named("name") && node.child_by_field_name("body").is_some() {
            return Some(self.syntax.reason_within(node).unwrap_or_else(|| {
                "formal does not translate this kind of function yet".to_string()
            }));
        }
        Syntax::children(node)
            .into_iter()
            .find_map(|child| self.absent(child, name))
    }

    pub(super) fn name_of(&self, node: Node<'t>) -> Outcome<Node<'t>> {
        self.need(node, "name")
    }

    pub(super) fn signature(&mut self, node: Node<'t>) -> Outcome<Signature<'t>> {
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        let mut parameters = Vec::new();
        let lists = form
            .part("receiver")
            .into_iter()
            .chain(form.part("parameters"));
        for list in lists {
            for (at, child) in Syntax::children(list).into_iter().enumerate() {
                let own = match self.syntax.form(child) {
                    Some(held) if held.kind == "receiver" => Some("self"),
                    Some(held) if held.kind == "name" && at == 0 => {
                        (self.language.setting("receiver") == Some("first"))
                            .then(|| self.syntax.text(child))
                    }
                    _ => None,
                };
                if let (Some(name), Some(owner)) = (own, self.frame.owner.clone()) {
                    parameters.push((name, Some(owner)));
                    continue;
                }
                if let Some(form) = self.syntax.form(child)
                    && let (Some(_), Some(ty)) = (form.part("pattern"), form.part("type"))
                {
                    let name = PLACES.get(at).ok_or_else(|| self.unknown(child))?;
                    parameters.push((*name, Some(self.ty(ty)?)));
                    continue;
                }
                let (names, ty) = match self.syntax.form(child) {
                    Some(held) if held.kind == "parameter" => {
                        (held.all("name").collect::<Vec<_>>(), held.part("type"))
                    }
                    Some(held) if held.kind == "name" => (vec![child], None),
                    _ => return Err(self.unknown(child)),
                };
                if let [only] = names.as_slice()
                    && self.is_passed(self.syntax.text(*only))
                {
                    continue;
                }
                for name in names {
                    if self
                        .syntax
                        .form(name)
                        .is_none_or(|form| form.kind != "name")
                    {
                        return Err(self.unknown(name));
                    }
                    let ty = ty.map(|ty| self.ty(ty)).transpose()?;
                    parameters.push((self.syntax.text(name), ty));
                }
            }
        }
        Ok(Signature {
            parameters,
            result: form.part("result").map(|ty| self.ty(ty)).transpose()?,
            body: form.part("body").ok_or_else(|| self.unknown(node))?,
        })
    }

    fn unpack_parameters(&mut self, node: Node<'t>) -> Outcome<()> {
        let lists = self
            .syntax
            .form(node)
            .and_then(|form| form.part("parameters"));
        for (at, child) in lists
            .map_or_else(Vec::new, Syntax::children)
            .into_iter()
            .enumerate()
        {
            let form = self.syntax.form(child);
            let Some(pattern) = form.and_then(|form| form.part("pattern")) else {
                continue;
            };
            let value = PLACES.get(at).and_then(|name| self.find(name));
            let value = value.ok_or_else(|| self.unknown(child))?;
            if self.reach.open && matches!(self.types.head(&value.ty), Type::Outside(_)) {
                self.outside_parts(child, pattern, &value)?;
                continue;
            }
            if !self.mutable(pattern).is_empty() {
                return Err(self.unknown(child));
            }
            self.unpack(child, pattern, value, None)?;
        }
        Ok(())
    }

    fn results(&self, node: Node<'t>) -> Vec<&'t str> {
        self.syntax
            .form(node)
            .and_then(|form| form.part("result"))
            .and_then(|result| self.syntax.form(result))
            .filter(|form| form.kind == "results")
            .into_iter()
            .flat_map(|form| form.all("item"))
            .filter_map(|item| self.syntax.form(item))
            .flat_map(|form| form.all("name"))
            .map(|name| self.syntax.text(name))
            .collect()
    }

    fn begin(&mut self, node: Node<'t>, named: &[&'t str], result: &Type) -> Outcome<()> {
        let types = match self.types.head(result) {
            Type::Tuple(types) if named.len() > 1 => types,
            _ => vec![result.clone()],
        };
        for (name, ty) in named.iter().zip(types) {
            if *name != "_" {
                let text = ty.zero().ok_or_else(|| self.unknown(node))?;
                self.introduce(name, &Value { text, ty });
            }
        }
        Ok(())
    }

    /// The parameters that the function can change, with those it changes through a reference.
    fn free(
        &self,
        node: Node<'t>,
        lent: &[&'t str],
        parameters: &[(&'t str, Type)],
        changed: &mut Vec<&'t str>,
    ) -> Vec<&'t str> {
        let mut free = lent.to_vec();
        let referring = parameters.iter().filter(|(_, ty)| self.refers(ty));
        free.extend(referring.map(|(name, _)| *name));
        changed.extend(&free);
        let form = self.syntax.form(node);
        let lists = form.into_iter().flat_map(|form| form.all("parameters"));
        for child in lists.flat_map(Syntax::children) {
            if let Some(form) = self.syntax.form(child)
                && form.part("own").is_some()
            {
                match form.kind {
                    "receiver" => free.push("self"),
                    _ => free.extend(form.all("name").map(|name| self.syntax.text(name))),
                }
            }
        }
        free
    }

    pub(super) fn whole_body(
        &mut self,
        node: Node<'t>,
        body: Node<'t>,
        result: &Type,
    ) -> Outcome<()> {
        self.heads_for(body, result);
        let value = self.body(body)?;
        match value {
            Some(value) if value.ty == Type::Never => {}
            Some(value) => {
                let value = self.coerced(value, result);
                let same = self.same(body, &value.ty, result);
                if let Err(why) = &same
                    && let Some(last) = Syntax::children(body).last()
                {
                    self.blamed_on(self.syntax.plain(*last), why);
                }
                same?;
                self.answer(node, &value.text)?;
            }
            None => {
                if !self.types.unify(result, &Type::Unit) {
                    return Err(refusal(node, "a path of the function ends without a value"));
                }
                self.answer(node, "()")?;
            }
        }
        Ok(())
    }

    fn promised(&mut self, result: Option<Type>) -> Type {
        match result {
            Some(ty) => ty,
            None if self.language.setting("result") == Some("unit") => Type::Unit,
            None => self.types.open(),
        }
    }

    pub(super) fn lean_name(
        &self,
        name: &str,
        node: Node<'t>,
        instance: Option<&Instance<'t>>,
    ) -> String {
        let mut plain = self.whole(node, name).replace('.', "_");
        if let Some(taken) = self.apart(node, name) {
            plain = format!("{plain}'{taken}");
        }
        let copy = instance.map_or_else(String::new, |at| format!("'{}", at.at + 1));
        let taken = |lean: &str| {
            let home = self.homes.get(&format!("{lean} "));
            home.is_some_and(|home| *home != node.id())
        };
        let first = format!("{plain}{copy}");
        if !self.checked() || !taken(&first) {
            return first;
        }
        let mut others = (2..).map(|at| format!("{plain}_{at}{copy}"));
        others.find(|lean| !taken(lean)).unwrap_or(first)
    }

    pub(super) fn function(
        &mut self,
        name: &'t str,
        node: Node<'t>,
        instance: Option<Instance<'t>>,
    ) -> Outcome<()> {
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(node));
        self.calling.push(node.id());
        let done = self.function_here(name, node, instance);
        self.calling.pop();
        self.from = from;
        done
    }

    fn inner_body(&mut self, node: Node<'t>, body: Node<'t>, result: &Type) -> Outcome<()> {
        self.bodies.push(body);
        if self.reach.open {
            self.unknown_constants(node)?;
        }
        self.unpack_parameters(node)?;
        if self.syntax.has_modules() {
            if let Some(item) = self.buried(node) {
                let text = self.syntax.text(item);
                let text = text.lines().next().unwrap_or(text);
                return Err(refusal(
                    item,
                    &format!("formal does not follow `{text}` in an inner block"),
                ));
            }
            self.from.push(body_of(node));
        }
        self.whole_body(node, body, result)
    }

    fn repeats(&self, node: Node<'t>, name: &str, lines: &[(usize, String)]) -> Outcome<bool> {
        let recursive = self.recursive.iter().any(|held| held == name);
        if recursive && !lines.iter().all(|(_, line)| is_followed(line)) {
            return Err(endless(node, name));
        }
        if recursive && self.lends_answer(node) {
            return Err(refusal(
                node,
                "a function that calls itself can go on with a reference that it lends",
            ));
        }
        Ok(recursive)
    }

    fn running(
        &self,
        name: &str,
        parameters: &[(&'t str, Type)],
        result: &Type,
        lent: &[&'t str],
    ) -> Option<Rc<Done>> {
        let kept = |ty: &Type| self.types.kept(ty, self.integer);
        let types: Option<Vec<Type>> = parameters.iter().map(|(_, ty)| kept(ty)).collect();
        let at = |name: &&str| parameters.iter().position(|(held, _)| held == name);
        let done = Done {
            name: name.to_string(),
            parameters: types?,
            result: kept(result)?,
            longer: Vec::new(),
            lent: lent.iter().filter_map(at).collect(),
            counts: lent.contains(&COUNT),
        };
        self.checked().then(|| Rc::new(done))
    }

    /// What an inner block of `node` declares, when it means something else there than at the top of
    /// the function.
    fn buried(&self, node: Node<'t>) -> Option<Node<'t>> {
        let kinds = [
            "function", "uses", "record", "choice", "alias", "constant", "global", "module",
            "unlike",
        ];
        let form = self.syntax.form(node);
        let declares = form.is_some_and(|form| kinds.contains(&form.kind));
        let home = || self.syntax.module_of(node);
        if declares && home().iter().any(|word| word == BURIED) {
            return Some(node);
        }
        let mut children = Syntax::children(node).into_iter();
        children.find_map(|child| self.buried(child))
    }

    pub(super) fn owner_here(&mut self, node: Node<'t>) -> Outcome<Option<Type>> {
        if let Some((_, ty)) = self.generics.iter().find(|(name, _)| *name == "Self") {
            return Ok(Some(ty.clone()));
        }
        let found = match self.owner_type(node) {
            Ok(None) => self.chosen_self(node),
            owner => owner,
        };
        if !self.reach.open || matches!(found, Ok(Some(_))) {
            return found;
        }
        let within = node.parent().and_then(|body| body.parent());
        let within = within.filter(|held| held.kind() == "trait_item");
        let within = within.and_then(|held| held.child_by_field_name("name"));
        let Some(owner) = self.owner(node).or(within) else {
            return found;
        };
        Ok(self.stands_outside(self.syntax.text(owner)))
    }

    fn settled_type(&self, node: Node<'t>, what: &str, ty: &Type) -> Outcome<Type> {
        self.types
            .kept(ty, self.integer)
            .ok_or_else(|| refusal(node, &format!("formal cannot tell the type of {what}")))
    }

    fn settled_types(
        &mut self,
        node: Node<'t>,
        parameters: &[(&'t str, Type)],
    ) -> Outcome<Vec<(String, Type)>> {
        let settled = parameters.iter().map(|(name, ty)| {
            self.fill_type(ty, name);
            let ty = self.settled_type(node, &format!("the parameter `{name}`"), ty)?;
            Ok((escaped(name), ty))
        });
        settled.collect()
    }

    /// Puts the values that `functions` capture after the parameters, and before the counter.
    fn with_captured(
        &self,
        node: Node<'t>,
        settled: &mut Vec<(String, Type)>,
        functions: &[(&'t str, Type)],
    ) -> Outcome<()> {
        let counts = settled.last().is_some_and(|(name, _)| name == COUNT);
        let last = settled.len() - usize::from(counts);
        let captured = self.captured_by(functions).into_iter().map(|(name, ty)| {
            let ty = self.settled_type(node, "a captured value", &ty)?;
            Ok((name, ty))
        });
        let captured = captured.collect::<Outcome<Vec<_>>>()?;
        settled.splice(last..last, captured);
        Ok(())
    }

    fn known_parameters(
        &mut self,
        parameters: Vec<(&'t str, Option<Type>)>,
        lent: &[&'t str],
    ) -> Vec<(&'t str, Type)> {
        let counter = lent
            .contains(&COUNT)
            .then_some((COUNT, Some(Type::Int(STATE))));
        let parameters = parameters.into_iter().chain(counter);
        parameters
            .map(|(name, ty)| (name, ty.unwrap_or_else(|| self.types.open())))
            .collect()
    }

    fn all_changes(&self, node: Node<'t>, signature: &Signature<'t>) -> Vec<&'t str> {
        let written = self.reach.written.borrow();
        let known = signature.parameters.iter().map(|(name, _)| *name);
        let mut found = known.collect::<Vec<_>>();
        self.every_name(signature.body, &mut found);
        found.retain(|name| written.contains(&(node.id(), (*name).to_string())));
        found.extend(self.changes(signature.body, &signature.parameters));
        found
    }

    fn function_here(
        &mut self,
        name: &'t str,
        node: Node<'t>,
        instance: Option<Instance<'t>>,
    ) -> Outcome<()> {
        let lean = self.lean_name(name, node, instance.as_ref());
        let plain = |lean: &str| lean.split('\'').next().map(str::to_string);
        if self.open.iter().any(|open| plain(open) == plain(&lean)) {
            return Err(endless(node, name));
        }
        self.settled_home(node, &format!("{lean} "))?;
        if node.has_error() {
            return Err(refusal(node, &format!("formal cannot parse `{name}`")));
        }
        if let Some(why) = self.syntax.altered(name, node) {
            return Err(refusal(node, &why));
        }
        let generics = match instance {
            Some(instance) => instance.generics,
            None => self.generics(node)?,
        };
        let generics = std::mem::replace(&mut self.generics, generics);
        let owner = self.owner_here(node)?;
        let before = std::mem::replace(&mut self.frame.owner, owner.clone());
        let signature = self.signature(node);
        self.frame.owner = before;
        let signature = signature?;
        let named = self.results(node);
        let mut lent = self.lent_names(node);
        if self.needs_count(node) {
            lent.push(COUNT);
        }
        let mut changed = self.all_changes(node, &signature);
        let locals = self.locals(signature.body);
        let parameters = self.known_parameters(signature.parameters, &lent);
        self.owns_parameters(node, &parameters);
        let result = self.promised(signature.result);
        let free = self.free(node, &lent, &parameters, &mut changed);
        let scope = parameters.iter().map(|(name, ty)| Held {
            name,
            ty: ty.clone(),
            text: escaped(name),
            fixed: self.checked() && !free.contains(name),
        });
        let functions = self.functions_passed();
        let carried = self.carried_by(&functions);
        let scope = scope.chain(functions.iter().map(held_function));
        let frame = Frame {
            function: node.id(),
            owner,
            locals,
            changed,
            results: named.clone(),
            lent: lent.clone(),
            carried: carried.clone(),
            ..Frame::new(scope.collect(), result.clone())
        };
        let saved = std::mem::replace(&mut self.frame, frame);
        let copies = self.copies.len();
        let (answers, types, marked) = (self.answers.len(), self.types.count(), self.marked.len());
        self.open.push(lean.clone());
        if functions.is_empty() {
            self.frame.running = self.running(&lean, &parameters, &result, &lent);
        }
        self.begin(node, &named, &result)?;
        self.inner_body(node, signature.body, &result)?;
        self.generics = generics;
        let longer = self.settle_lists(signature.body, &parameters)?;
        let mut lines = std::mem::take(&mut self.frame.lines);
        self.settle_answers(answers)?;
        self.settle_copies(copies, &mut lines)?;
        self.settle_rest(&lean, (answers, types, marked), &mut lines)?;
        self.open.pop();
        let mut settled = self.settled_types(node, &parameters)?;
        self.with_captured(node, &mut settled, &functions)?;
        let result = self.settled_type(node, "the result", &result)?;
        let frame = std::mem::replace(&mut self.frame, saved);
        for (_, line) in lines.iter_mut() {
            *line = self.rendered(line, node)?;
        }
        self.settle_tables(node)?;
        let recursive = self.repeats(node, &lean, &lines)?;
        let changed = frame.changed.iter().map(|name| escaped(name));
        let changed = changed.chain(carried.iter().cloned()).collect();
        let done = Rc::new(Done {
            name: lean.clone(),
            parameters: settled.iter().map(|(_, ty)| ty.clone()).collect(),
            result,
            longer,
            lent: given_back(&settled, &lent, carried),
            counts: lent.contains(&COUNT),
        });
        self.done.push(Rc::clone(&done));
        self.definitions.push(Definition {
            name: defined(&lean),
            parameters: settled,
            result: done.gives(),
            lines: lines.taken(),
            changed,
            recursive,
        });
        Ok(())
    }

    fn settle_tables(&mut self, node: Node<'t>) -> Outcome<()> {
        let mut tables = std::mem::take(&mut self.tables);
        for table in tables.iter_mut() {
            table.ty = self.rendered(&table.ty, node)?;
            table.text = self.rendered(&table.text, node)?;
        }
        self.tables = tables;
        Ok(())
    }

    fn rendered(&self, line: &str, node: Node<'t>) -> Outcome<String> {
        let mut text = String::new();
        let mut rest = line;
        while let Some(at) = rest.find(['⟦', '⟪', '⧼', '⧚', '⧘']) {
            text += &rest[..at];
            let width = rest[at..].starts_with('⟦');
            let blank = rest[at..].starts_with('⧼');
            let turned = rest[at..].starts_with('⧚');
            let start = rest[at..].starts_with('⧘');
            let inner = &rest[at + '⟦'.len_utf8()..];
            let end = inner.find(['⟧', '⟫', '⧽', '⧛', '⧙']).unwrap_or(inner.len());
            let at = inner[..end].parse::<usize>().unwrap_or_default();
            let needing = self.needing.get(&at).filter(|_| self.reach.open);
            let ty = self.types.settled(&self.marked[at], self.integer);
            let ty =
                ty.ok_or_else(|| refusal(node, "formal cannot tell the type of each value"))?;
            text += &match &ty {
                ty if turned => Self::turner(ty).ok_or_else(|| {
                    self.reach.apart.borrow_mut().extend(needing);
                    refusal(node, NO_TURN)
                })?,
                ty if start => self.blank_text(ty).unwrap_or("default".to_string()),
                ty if blank => self.blank_text(ty).ok_or_else(|| {
                    let why = refusal(node, NO_DEFAULT);
                    if let (Type::Outside(_), Some(node)) = (ty, needing)
                        && self.reach.defaults.borrow_mut().insert(*node)
                    {
                        return why;
                    }
                    let mut blanks = self.reach.blanks.borrow_mut();
                    blanks.extend(needing.map(|node| (*node, why.clone())));
                    why
                })?,
                Type::Int(name) if width => (*name).to_string(),
                _ => ty.lean(),
            };
            rest = &inner[(end + '⟧'.len_utf8()).min(inner.len())..];
        }
        Ok(text + rest)
    }
}
