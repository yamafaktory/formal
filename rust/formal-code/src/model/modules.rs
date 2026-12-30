//! What a name refers to, in a language where each file is a module and imports its names.

use std::{
    cell::{
        OnceCell,
        RefCell,
    },
    collections::{
        HashMap,
        HashSet,
    },
};

use tree_sitter::Node;

use super::syntax::Syntax;

const STEPS: usize = 8;

pub(super) const ORDERS: [&str; 4] = [
    "Ordering",
    "cmp::Ordering",
    "std::cmp::Ordering",
    "core::cmp::Ordering",
];
const ORDER_CASES: [&str; 3] = ["Less", "Equal", "Greater"];

pub(super) type Module = Vec<String>;

pub(super) const BODY: &str = "fn ";
const KINDS: [&str; 6] = [
    "alias", "choice", "constant", "function", "global", "record",
];
pub(super) const BURIED: &str = "fn block";

pub(super) fn body_of(function: Node<'_>) -> String {
    format!("{BODY}{}", function.start_byte())
}

pub(super) fn words_of(text: &str) -> impl Iterator<Item = &str> {
    let words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
    words.filter(|word| !word.is_empty())
}

fn plain(module: &Module) -> Module {
    let mut words = module.iter();
    let held = words.by_ref().take_while(|word| !word.starts_with(BODY));
    held.cloned().collect()
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Import {
    pub(super) path: Vec<String>,
    pub(super) name: String,
}

#[derive(Default)]
pub(super) struct Modules {
    pub(super) files: Vec<Module>,
    imports: HashMap<Module, Vec<Import>>,
}

type Asked = (Module, Vec<String>, Option<Import>, usize);
type Case = (String, String);

/// What the names that formal looks up refer to. A chain of `use a::*` reaches one module on many
/// paths, so each answer is kept.
#[derive(Default)]
pub(super) struct Found<'t> {
    homes: RefCell<HashMap<usize, Module>>,
    items: RefCell<HashMap<(String, Asked), Vec<Node<'t>>>>,
    cases: RefCell<HashMap<(Module, String, usize), Vec<Case>>>,
    /// Each `impl` of a trait that is for one type: the trait, and the name of the type.
    owners: OnceCell<Vec<(&'t str, Node<'t>)>>,
    /// The types that the fields of one name have.
    fields: OnceCell<HashMap<&'t str, Vec<Node<'t>>>>,
    uses: OnceCell<Vec<Node<'t>>>,
    /// Whether a name starts the path of a module of the project, by the module that names it.
    own_modules: RefCell<HashMap<(Module, String), bool>>,
    /// The type that each function belongs to.
    pub(super) held_by: RefCell<HashMap<usize, Option<Node<'t>>>>,
    /// Whether an `impl` that formal cannot read holds a function, by its type and its name.
    pub(super) unread: RefCell<HashMap<(Option<String>, String), bool>>,
}

pub(super) fn imports(text: &str) -> Vec<Import> {
    let mut found = Vec::new();
    let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
    branch(&text, &[], &mut found);
    found
}

fn branch(text: &str, above: &[String], found: &mut Vec<Import>) {
    let words = |path: &str| -> Vec<String> {
        let words = path.split("::").map(str::trim);
        let words = words.filter(|word| !word.is_empty()).map(str::to_string);
        above.iter().cloned().chain(words).collect()
    };
    if let Some((path, rest)) = text.split_once('{') {
        let path = words(path);
        let inner = rest.trim_end().strip_suffix('}').unwrap_or(rest);
        let mut depth = 0;
        let parts = inner.split(|letter| {
            depth += i32::from(letter == '{') - i32::from(letter == '}');
            letter == ',' && depth == 0
        });
        for part in parts.filter(|part| !part.trim().is_empty()) {
            branch(part, &path, found);
        }
        return;
    }
    let (path, name) = match text.split_once(" as ") {
        Some((path, name)) => (path, Some(name.trim().to_string())),
        None => (text, None),
    };
    let mut path = words(path);
    if path.len() > 1 && path.last().is_some_and(|word| word == "self") {
        path.pop();
    }
    if let Some(name) = name.or(path.last().cloned()) {
        found.push(Import { path, name });
    }
}

impl<'t> Syntax<'t> {
    pub(super) fn has_modules(&self) -> bool {
        !self.modules.files.is_empty()
    }

    pub(super) fn module_of(&self, node: Node<'t>) -> Module {
        if let Some(known) = self.found.homes.borrow().get(&node.id()) {
            return known.clone();
        }
        let module = self.home(node);
        let mut homes = self.found.homes.borrow_mut();
        homes.insert(node.id(), module.clone());
        module
    }

    fn home(&self, node: Node<'t>) -> Module {
        let mut inner = Vec::new();
        let mut below = node;
        let mut item = node;
        while let Some(node) = below.parent() {
            match self.form(node) {
                Some(form) if form.kind == "module" => {
                    inner.extend(form.part("name").map(|name| self.text(name).to_string()));
                    item = node;
                }
                Some(form) if form.kind == "function" && self.has_modules() => {
                    if item.parent() != form.part("body") && !self.is_alone(item, node) {
                        inner.push(BURIED.to_string());
                    }
                    inner.push(body_of(node));
                    item = node;
                }
                Some(form) if matches!(form.kind, "owner" | "unlike") => item = node,
                _ => {}
            }
            below = node;
        }
        inner.reverse();
        let own = self.modules.files.get(self.part(node));
        let mut module = own.cloned().unwrap_or_default();
        module.extend(inner);
        module
    }

    /// The names among `words` that an import of all of `path` can bring in.
    fn brought(&self, path: &[String], words: &HashSet<&str>) -> Vec<String> {
        let from = path.iter().rev().find(|word| *word != "*");
        let inline = from.map_or_else(Vec::new, |from| self.named("module", from));
        let files = self.modules.files.iter().enumerate();
        let files = files.filter(|(_, file)| file.last() == from);
        let files: Vec<usize> = files.map(|(at, _)| at).collect();
        let within = |node: Node<'t>| {
            let inside = |held: &Node<'t>| held.byte_range().contains(&node.start_byte());
            files.contains(&self.part(node)) || inline.iter().any(inside)
        };
        let uses = self.found.uses.get_or_init(|| {
            let mut uses = Vec::new();
            self.uses(self.root, &mut uses);
            uses
        });
        let own = !files.is_empty() || !inline.is_empty();
        let opaque = uses
            .iter()
            .any(|held| within(*held) && self.text(*held).contains("::*"));
        let every = !own || opaque;
        let imported = uses.iter().filter(|held| every || within(**held));
        let imported: HashSet<&str> = imported
            .flat_map(|held| words_of(self.text(*held)))
            .collect();
        let arch = path.get(1).is_some_and(|word| word == "arch");
        let known = words.iter().filter(|word| {
            let declared = KINDS.iter().flat_map(|kind| self.named(kind, word));
            let mut declared = declared.filter(|held| every || within(*held));
            (imported.contains(*word) || declared.next().is_some())
                && (!arch || word.starts_with(['_', 'v']))
        });
        known.map(ToString::to_string).collect()
    }

    /// Whether only the block that declares `item` names it in `function`. Then the declaration means
    /// the same at the top of the function.
    fn is_alone(&self, item: Node<'t>, function: Node<'t>) -> bool {
        let Some((form, block)) = self.form(item).zip(item.parent()) else {
            return false;
        };
        if form.kind == "owner" {
            return true;
        }
        let text = self.text(function);
        let start = function.start_byte();
        let around = [
            &text[..block.start_byte() - start],
            &text[block.end_byte() - start..],
        ];
        let around: HashSet<&str> = around.into_iter().flat_map(words_of).collect();
        let names: Vec<String> = match (form.kind, form.part("name"), form.part("path")) {
            ("uses", _, Some(path)) => {
                let mut names = Vec::new();
                for import in imports(self.text(path)) {
                    if import.name != "*" {
                        names.push(import.name);
                        continue;
                    }
                    let owner = import.path.iter().rev().find(|word| *word != "*");
                    let owner = owner.map_or_else(Vec::new, |owner| self.named("choice", owner));
                    let [owner] = owner.as_slice() else {
                        names.extend(self.brought(&import.path, &around));
                        continue;
                    };
                    let cases = owner
                        .child_by_field_name("body")
                        .map_or_else(Vec::new, Self::children);
                    let cases = cases
                        .into_iter()
                        .filter_map(|case| case.child_by_field_name("name"));
                    names.extend(cases.map(|case| self.text(case).to_string()));
                }
                names
            }
            ("constant", Some(name), _) if self.text(name) == "_" => return true,
            (kind, Some(name), _) if KINDS.contains(&kind) => vec![self.text(name).to_string()],
            _ => return false,
        };
        let again = names.iter().flat_map(|name| {
            let kinds = KINDS.iter();
            kinds.flat_map(|kind| self.named(kind, name))
        });
        let mut again = again.filter(|held| *held != item);
        !names.iter().any(|name| around.contains(name.as_str()))
            && !again.any(|held| block.byte_range().contains(&held.start_byte()))
    }

    pub(super) fn read_imports(&mut self, files: Vec<Module>) {
        self.modules.files = files;
        self.found = Found::default();
        let mut uses = Vec::new();
        self.uses(self.root, &mut uses);
        for node in uses {
            let module = self.module_of(node);
            let path = self.form(node).and_then(|form| form.part("path"));
            let mut found = path.map_or_else(Vec::new, |path| imports(self.text(path)));
            let other = self.form(node).and_then(|form| form.part("name"));
            if let (Some(other), [only]) = (other, found.as_mut_slice()) {
                only.name = self.text(other).to_string();
            }
            self.modules
                .imports
                .entry(module)
                .or_default()
                .extend(found);
        }
        let held = &self.modules.imports;
        let longer = held.iter().map(|(module, held)| {
            let held = held.iter().map(|import| {
                let path = self.standard_path(module, &import.path, Some(import), STEPS);
                let path = path.unwrap_or_else(|| import.path.clone());
                let name = import.name.clone();
                Import { path, name }
            });
            (module.clone(), held.collect())
        });
        self.modules.imports = longer.collect();
        self.found = Found::default();
    }

    /// The path in the standard library that `path` reaches through the names that these files
    /// give to its parts, such as `crate::alloc` after `extern crate alloc`.
    fn standard_path(
        &self,
        from: &Module,
        path: &[String],
        skip: Option<&Import>,
        steps: usize,
    ) -> Option<Vec<String>> {
        let steps = steps.checked_sub(1)?;
        for (place, word) in path.iter().enumerate() {
            let at = self.module(from, &path[..place], skip, STEPS)?;
            if matches!(word.as_str(), "crate" | "self" | "super")
                || self.child(&at, word).is_some()
            {
                continue;
            }
            if !self.named("module", word).is_empty() {
                return None;
            }
            let import = self.import(&at, word, skip.filter(|_| place == 0));
            let Some(import) = import else {
                let standard = self.language.standard.contains(word);
                return (place == 0 && standard).then(|| path.to_vec());
            };
            let rest = path[place + 1..].iter().cloned();
            let whole: Vec<String> = import.path.iter().cloned().chain(rest).collect();
            return self.standard_path(&at, &whole, Some(import), steps);
        }
        None
    }

    pub(super) fn owners(&self) -> &[(&'t str, Node<'t>)] {
        self.found.owners.get_or_init(|| {
            let mut found = Vec::new();
            self.gather_owners(self.root, &mut found);
            found
        })
    }

    fn gather_owners(&self, node: Node<'t>, found: &mut Vec<(&'t str, Node<'t>)>) {
        if let Some(form) = self.form(node)
            && form.kind == "owner"
            && form.setting("is") != Some("blanket")
            && let (Some(held), Some(name)) = (form.part("trait"), form.part("name"))
        {
            let held = self.text(held);
            found.push((held.rsplit("::").next().unwrap_or(held), name));
        }
        for child in Self::children(node) {
            self.gather_owners(child, found);
        }
    }

    /// The types of the fields named `name`.
    pub(super) fn fields(&self, name: &str) -> &[Node<'t>] {
        let fields = self.found.fields.get_or_init(|| {
            let mut found = HashMap::new();
            self.gather_fields(self.root, &mut found);
            found
        });
        fields.get(name).map_or(&[], Vec::as_slice)
    }

    fn gather_fields(&self, node: Node<'t>, found: &mut HashMap<&'t str, Vec<Node<'t>>>) {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "field_declaration"
                && let (Some(held), Some(ty)) = (
                    child.child_by_field_name("name"),
                    child.child_by_field_name("type"),
                )
            {
                found.entry(self.text(held)).or_default().push(ty);
            }
            self.gather_fields(child, found);
        }
    }

    fn uses(&self, node: Node<'t>, found: &mut Vec<Node<'t>>) {
        if self.form(node).is_some_and(|form| form.kind == "uses") {
            found.push(node);
        }
        for child in Self::children(node) {
            self.uses(child, found);
        }
    }

    /// The names that the code gives the library's `name`, with that one.
    pub(super) fn names_of<'n>(&'n self, name: &'n str) -> Vec<&'n str> {
        let mut found = vec![name];
        let mut at = 0;
        while let Some(next) = found.get(at).copied() {
            let held = self.modules.imports.values().flatten();
            let held = held.filter(|import| import.path.last().is_some_and(|last| last == next));
            for import in held {
                if !found.contains(&import.name.as_str()) {
                    found.push(&import.name);
                }
            }
            at += 1;
        }
        found
    }

    pub(super) fn imports_from(&self, module: &str) -> bool {
        let mut held = self.modules.imports.values().flatten();
        held.any(|import| import.path.iter().any(|word| word == module))
    }

    fn import(&self, module: &Module, name: &str, skip: Option<&Import>) -> Option<&Import> {
        let held = self.modules.imports.get(module)?.iter();
        let mut held = held.filter(|import| import.name == name && Some(*import) != skip);
        let first = held.next()?;
        held.all(|other| other == first).then_some(first)
    }

    fn child(&self, module: &Module, name: &str) -> Option<Module> {
        let declared = self.named("module", name).into_iter();
        let declared: Vec<Node<'t>> = declared
            .filter(|node| self.module_of(*node) == *module)
            .collect();
        let [own] = declared.as_slice() else {
            return None;
        };
        self.altered(name, *own).is_none().then(|| {
            let mut child = module.clone();
            child.push(name.to_string());
            child
        })
    }

    fn library(&self, name: &str) -> Option<Module> {
        let mut files = self.modules.files.iter();
        let found = files.any(|file| file.first().is_some_and(|first| first == name));
        found.then(|| vec![name.to_string()])
    }

    fn module(
        &self,
        from: &Module,
        path: &[String],
        skip: Option<&Import>,
        steps: usize,
    ) -> Option<Module> {
        let mut at = from.clone();
        for (place, word) in path.iter().enumerate() {
            at = match word.as_str() {
                "crate" if place == 0 => vec![from.first()?.clone()],
                "self" if place == 0 => plain(&at),
                "super" => {
                    at = plain(&at);
                    at.pop();
                    (!at.is_empty()).then_some(at)?
                }
                _ => {
                    let skip = skip.filter(|_| place == 0);
                    let import = self.import(&at, word, skip);
                    if let Some(child) = self.child(&at, word) {
                        child
                    } else if let (Some(import), Some(steps)) = (import, steps.checked_sub(1)) {
                        self.module(&at, &import.path, Some(import), steps)?
                    } else {
                        let inside = at.last().is_some_and(|last| last.starts_with(BODY));
                        if place == 0 && inside && !self.binds(&at, word, skip) {
                            at.pop();
                            return self.module(&at, path, None, steps);
                        }
                        self.library(word).filter(|_| place == 0)?
                    }
                }
            };
        }
        Some(at)
    }

    pub(super) fn is_own_module(&self, from: &Module, path: &str) -> bool {
        let first = path.split("::").next().unwrap_or(path).trim().to_string();
        let asked = (from.clone(), first);
        if let Some(known) = self.found.own_modules.borrow().get(&asked) {
            return *known;
        }
        let found = self.starts_module(from.clone(), &asked.1);
        self.found.own_modules.borrow_mut().insert(asked, found);
        found
    }

    fn starts_module(&self, mut from: Module, first: &String) -> bool {
        loop {
            if self
                .module(&from, std::slice::from_ref(first), None, STEPS)
                .is_some()
            {
                return true;
            }
            if from.last().is_none_or(|last| !last.starts_with(BODY)) {
                return !self.named("module", first).is_empty();
            }
            from.pop();
        }
    }

    pub(super) fn items(&self, kinds: &[&str], from: &Module, path: &str) -> Vec<Node<'t>> {
        let path: Vec<String> = path
            .split("::")
            .map(|word| word.trim().to_string())
            .collect();
        let mut from = from.clone();
        loop {
            let found = self.reached(kinds, &from, &path, None, STEPS);
            let inside = from.last().is_some_and(|last| last.starts_with(BODY));
            if !found.is_empty() || !inside || self.binds(&from, &path[0], None) {
                return found;
            }
            from.pop();
        }
    }

    /// Whether `path` finds its type through a `use` that names the type. Such a `use` can give the
    /// type its old name when the type gets a new one, so `path` stays as it is.
    pub(super) fn keeps_name(&self, kinds: &[&str], from: &Module, path: &str) -> bool {
        let words = path.split("::").map(|word| word.trim().to_string());
        let path: Vec<String> = words.collect();
        let mut from = from.clone();
        while self.reached(kinds, &from, &path, None, STEPS).is_empty() {
            if from.last().is_none_or(|last| !last.starts_with(BODY)) {
                return false;
            }
            from.pop();
        }
        self.is_passed(kinds, &from, &path, None, STEPS)
    }

    fn is_passed(
        &self,
        kinds: &[&str],
        from: &Module,
        path: &[String],
        skip: Option<&Import>,
        steps: usize,
    ) -> bool {
        let Some((name, above)) = path.split_last() else {
            return false;
        };
        let (Some(module), Some(steps)) =
            (self.module(from, above, skip, steps), steps.checked_sub(1))
        else {
            return false;
        };
        let mut named = kinds.iter().flat_map(|kind| self.named(kind, name));
        if named.any(|node| self.module_of(node) == module && !self.is_method(node)) {
            return false;
        }
        if self.import(&module, name, skip).is_some() {
            return true;
        }
        let mut held = self.modules.imports.get(&module).into_iter().flatten();
        held.any(|import| {
            let mut path = import.path.clone();
            path.pop();
            path.push(name.clone());
            import.name == "*"
                && Some(import) != skip
                && self.is_passed(kinds, &module, &path, Some(import), steps)
        })
    }

    fn is_method(&self, node: Node<'t>) -> bool {
        let mut above = node.parent();
        while let Some(held) = above {
            match self.form(held).map(|form| form.kind) {
                Some("owner") => return true,
                Some("function" | "module") => return false,
                _ => above = held.parent(),
            }
        }
        false
    }

    fn binds(&self, module: &Module, name: &str, skip: Option<&Import>) -> bool {
        let held = self.modules.imports.get(module).into_iter().flatten();
        let mut held = held.filter(|import| Some(*import) != skip);
        held.any(|import| {
            import.name == name
                || import.name == "*"
                    && self
                        .variants(module, import)
                        .is_none_or(|variants| variants.contains(&name))
        })
    }

    /// The names that `import` brings in when it takes each variant of a type of these files.
    fn variants(&self, module: &Module, import: &Import) -> Option<Vec<&'t str>> {
        let (_, path) = import.path.split_last()?;
        let first = path.first()?;
        let mut from = module.clone();
        let found = loop {
            let found = self.reached(&["choice"], &from, path, Some(import), STEPS);
            let inside = from.last().is_some_and(|last| last.starts_with(BODY));
            let mut held = self.modules.imports.get(&from).into_iter().flatten();
            if !found.is_empty() || !inside || held.any(|held| held.name == *first) {
                break found;
            }
            from.pop();
        };
        let [choice] = found.as_slice() else {
            return None;
        };
        let body = self.form(*choice)?.part("body")?;
        let cases = Self::children(body);
        let names = cases.iter().map(|case| case.child_by_field_name("name"));
        names.map(|name| Some(self.text(name?))).collect()
    }

    fn choices(&self, module: &Module, path: &[String], skip: &Import) -> Vec<Node<'t>> {
        let mut from = module.clone();
        loop {
            let found = self.reached(&["choice"], &from, path, Some(skip), STEPS);
            let inside = from.last().is_some_and(|last| last.starts_with(BODY));
            let first = path.first().map_or("", String::as_str);
            if !found.is_empty() || !inside || self.binds(&from, first, Some(skip)) {
                return found;
            }
            from.pop();
        }
    }

    fn reached(
        &self,
        kinds: &[&str],
        from: &Module,
        path: &[String],
        skip: Option<&Import>,
        steps: usize,
    ) -> Vec<Node<'t>> {
        let asked = (from.clone(), path.to_vec(), skip.cloned(), steps);
        let asked = (kinds.join(" "), asked);
        if let Some(known) = self.found.items.borrow().get(&asked) {
            return known.clone();
        }
        let found = self.reach(kinds, from, path, skip, steps);
        let mut items = self.found.items.borrow_mut();
        items.insert(asked, found.clone());
        found
    }

    fn reach(
        &self,
        kinds: &[&str],
        from: &Module,
        path: &[String],
        skip: Option<&Import>,
        steps: usize,
    ) -> Vec<Node<'t>> {
        let Some((name, above)) = path.split_last() else {
            return Vec::new();
        };
        let Some(module) = self.module(from, above, skip, steps) else {
            return Vec::new();
        };
        let named = kinds.iter().flat_map(|kind| self.named(kind, name));
        let own: Vec<Node<'t>> = named
            .filter(|node| self.module_of(*node) == module && !self.is_method(*node))
            .collect();
        let Some(steps) = steps.checked_sub(1).filter(|_| own.is_empty()) else {
            return own;
        };
        if let Some(import) = self.import(&module, name, skip) {
            return self.reached(kinds, &module, &import.path, Some(import), steps);
        }
        let mut found: Vec<Node<'t>> = Vec::new();
        for import in self.modules.imports.get(&module).into_iter().flatten() {
            if import.name == "*" && Some(import) != skip {
                let mut path = import.path.clone();
                path.pop();
                path.push(name.clone());
                found.extend(self.reached(kinds, &module, &path, Some(import), steps));
            }
        }
        found.dedup_by_key(|node| node.id());
        found
    }

    pub(super) fn imported_case(&self, from: &Module, name: &str) -> Option<(String, String)> {
        let start = from;
        let mut from = from.clone();
        let path: Vec<String> = name
            .split("::")
            .map(|word| word.trim().to_string())
            .collect();
        let (name, above) = path.split_last()?;
        if !above.is_empty() {
            return self.case_through(from, above, name);
        }
        loop {
            let found = self.cases_in(&from, name, STEPS);
            if let [only] = found.as_slice() {
                let kinds = ["choice"];
                let same = only.0.contains("::")
                    || self.items(&kinds, start, &only.0) == self.items(&kinds, &from, &only.0);
                return same.then(|| only.clone());
            }
            let inside = from.last().is_some_and(|last| last.starts_with(BODY));
            if !found.is_empty() || !inside || self.binds(&from, name, None) {
                return None;
            }
            from.pop();
        }
    }

    fn case_through(
        &self,
        mut from: Module,
        above: &[String],
        name: &str,
    ) -> Option<(String, String)> {
        loop {
            if let Some(module) = self.module(&from, above, None, STEPS) {
                let mut found = self.cases_in(&module, name, STEPS);
                return found.pop().filter(|_| found.is_empty());
            }
            let inside = from.last().is_some_and(|last| last.starts_with(BODY));
            if !inside || self.binds(&from, &above[0], None) {
                return None;
            }
            from.pop();
        }
    }

    fn cases_in(&self, module: &Module, name: &str, steps: usize) -> Vec<Case> {
        let asked = (module.clone(), name.to_string(), steps);
        if let Some(known) = self.found.cases.borrow().get(&asked) {
            return known.clone();
        }
        let mut found = Vec::new();
        self.gather_cases(module, name, steps, &mut found);
        found.sort();
        found.dedup();
        let mut cases = self.found.cases.borrow_mut();
        cases.insert(asked, found.clone());
        found
    }

    fn gather_cases(&self, module: &Module, name: &str, steps: usize, found: &mut Vec<Case>) {
        for import in self.modules.imports.get(module).into_iter().flatten() {
            let Some((last, above)) = import.path.split_last() else {
                continue;
            };
            if import.name != name && import.name != "*" {
                continue;
            }
            let wanted = if import.name == "*" { name } else { last };
            let path = above.join("::");
            if ORDERS.contains(&path.as_str()) && ORDER_CASES.contains(&wanted) {
                found.push((path, wanted.to_string()));
                continue;
            }
            for node in self.choices(module, above, import) {
                let Some(form) = self.form(node) else {
                    continue;
                };
                let body = form.part("body").map_or_else(Vec::new, Self::children);
                let holds = body.iter().any(|case| {
                    let own = case.child_by_field_name("name");
                    own.is_some_and(|own| self.text(own) == wanted)
                });
                let mut home = self.module_of(node);
                let own = form.part("name").map(|name| self.text(name).to_string());
                if holds && plain(&home) == home {
                    home.extend(own);
                    found.push((home.join("::"), wanted.to_string()));
                } else if let Some(own) = own.filter(|_| holds)
                    && self.items(&["choice"], module, &own) == [node]
                {
                    found.push((own, wanted.to_string()));
                }
            }
            if let Some(steps) = steps.checked_sub(1)
                && let Some(inner) = self.module(module, above, Some(import), steps)
            {
                found.extend(self.cases_in(&inner, wanted, steps));
            }
        }
    }

    pub(super) fn imported(&self, from: &Module, name: &str) -> Option<String> {
        let scopes = (0..=from.len()).rev().map(|end| from[..end].to_vec());
        let mut scopes = scopes.take_while(|scope| scope.len() >= plain(from).len());
        scopes.find_map(|scope| {
            let held = self.modules.imports.get(&scope)?;
            let found = held.iter().find(|import| import.name == name)?;
            Some(found.path.join("::"))
        })
    }

    pub(super) fn foreign(&self, from: &Module, name: &str) -> bool {
        let first = name.split("::").next().unwrap_or(name);
        let scopes = (0..=from.len()).rev().map(|end| from[..end].to_vec());
        let scopes = scopes.take_while(|scope| scope.len() >= plain(from).len());
        let held: Vec<&Import> = scopes
            .filter_map(|scope| self.modules.imports.get(&scope))
            .flatten()
            .collect();
        let held = held.into_iter();
        let mut held = held.filter(|import| import.name == first);
        held.any(|import| {
            let root = import.path.first().map_or("", String::as_str);
            !self.language.standard.iter().any(|held| held == root)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_name_of_an_import_keeps_its_path() {
        let text = "crate::a::{\n    self, b::C as D,\n    e::{f, *},\n}";
        let found: Vec<(String, String)> = imports(text)
            .into_iter()
            .map(|import| (import.path.join("::"), import.name))
            .collect();
        let wanted = [
            ("crate::a", "a"),
            ("crate::a::b::C", "D"),
            ("crate::a::e::f", "f"),
            ("crate::a::e::*", "*"),
        ];
        assert_eq!(
            found,
            wanted.map(|(path, name)| (path.to_string(), name.to_string()))
        );
    }
}
