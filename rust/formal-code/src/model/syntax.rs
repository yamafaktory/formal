//! The forms of a file, as the query of its language names them.

use std::{
    cell::{
        Cell,
        RefCell,
    },
    collections::{
        HashMap,
        HashSet,
    },
    ops::Range,
};

use streaming_iterator::StreamingIterator;
use tree_sitter::{
    Node,
    Query,
    QueryCursor,
    Tree,
};

use super::{
    erased::INNER,
    language::Language,
    modules::{
        Found,
        Module,
        Modules,
    },
    shares::shared,
};

pub(super) struct Form<'t> {
    pub(super) kind: &'static str,
    parts: Vec<(&'static str, Node<'t>)>,
    settings: Vec<(&'static str, &'static str)>,
    pattern: usize,
}

impl<'t> Form<'t> {
    pub(super) fn part(&self, name: &str) -> Option<Node<'t>> {
        self.all(name).next()
    }

    pub(super) fn all(&self, name: &str) -> impl Iterator<Item = Node<'t>> {
        self.parts
            .iter()
            .filter(move |(part, _)| *part == name)
            .map(|(_, node)| *node)
    }

    pub(super) fn is_place(&self) -> bool {
        matches!(self.kind, "name" | "get" | "part" | "item")
    }

    pub(super) fn setting(&self, name: &str) -> Option<&'static str> {
        self.settings
            .iter()
            .find(|(key, _)| *key == name)
            .map(|(_, value)| *value)
    }
}

pub(super) type Binder<'t> = (Node<'t>, &'t str, bool);

type Forms<'t> = HashMap<usize, Form<'t>>;
type Names<'t> = HashMap<&'t str, Vec<(&'static str, Node<'t>)>>;

const NAMED: [&str; 12] = [
    "alias",
    "choice",
    "constant",
    "function",
    "global",
    "imports",
    "module",
    "owner",
    "record",
    "sentinel",
    "shortened",
    "unlike",
];

/// The names that `Writers` holds, for one set of plain calls and one list of skipped names.
pub(super) type Known<'t> = (HashSet<&'t str>, HashSet<usize>, Vec<String>);

pub(super) struct Syntax<'t> {
    forms: HashMap<usize, Form<'t>>,
    calls: HashMap<usize, Form<'t>>,
    pub(super) own_copies: Cell<bool>,
    /// What `Writers` found for each function.
    pub(super) writers: RefCell<HashMap<usize, Vec<Known<'t>>>>,
    /// The locals that each function declares with a type that holds no reference.
    pub(super) plain_locals: RefCell<HashMap<usize, HashSet<&'t str>>>,
    /// The names that each part of the code can change when their values hold references.
    pub(super) passed: RefCell<HashMap<usize, Vec<&'t str>>>,
    /// Where each function names a local for the last time.
    pub(super) last_named: RefCell<HashMap<usize, HashMap<&'t str, usize>>>,
    pub(super) language: &'t Language,
    pub(super) source: &'t str,
    pub(super) root: Node<'t>,
    starts: Vec<usize>,
    inner: Vec<Node<'t>>,
    names: Names<'t>,
    pub(super) binders: Vec<Binder<'t>>,
    pub(super) modules: Modules,
    pub(super) found: Found<'t>,
}

fn inner_attributes(root: Node<'_>) -> Vec<Node<'_>> {
    let mut found = Vec::new();
    let mut waiting = vec![root];
    while let Some(node) = waiting.pop() {
        if node.kind() == INNER {
            found.push(node);
        }
        let mut cursor = node.walk();
        waiting.extend(node.named_children(&mut cursor));
    }
    found
}

impl<'t> Syntax<'t> {
    /// What the query says about the code in `share`.
    fn forms_in(
        tree: &'t Tree,
        query: &'static Query,
        language: &'t Language,
        age: usize,
        source: &'t str,
        share: Range<usize>,
    ) -> (Forms<'t>, Forms<'t>) {
        let names = query.capture_names();
        let mut forms: Forms<'t> = HashMap::new();
        let mut calls: Forms<'t> = HashMap::new();
        let mut cursor = QueryCursor::new();
        cursor.set_byte_range(share);
        let mut matches = cursor.matches(query, tree.root_node(), source.as_bytes());
        while let Some(found) = matches.next() {
            let mut whole = None;
            let mut parts = Vec::new();
            let mut seen = Vec::new();
            for capture in found.captures {
                let name = names[capture.index as usize];
                if name.contains('.') || name.starts_with('_') {
                    seen.push(capture.node);
                }
                if let Some((_, part)) = name.split_once('.') {
                    parts.push((part, capture.node));
                } else if !name.starts_with('_') {
                    whole = Some((name, capture.node));
                }
            }
            let Some((kind, node)) = whole else { continue };
            let settings: Vec<(&'static str, &'static str)> = query
                .property_settings(found.pattern_index)
                .iter()
                .filter_map(|set| Some((&*set.key, set.value.as_deref()?)))
                .collect();
            if let Some((_, part)) = settings.iter().find(|(key, _)| *key == "every") {
                let of = parts.iter().find(|(held, _)| *held == "of");
                let children = Self::children(of.map_or(node, |(_, of)| *of));
                parts.extend(children.iter().map(|child| (*part, *child)));
                seen.extend(children);
            }
            let form = Form {
                kind,
                parts,
                settings,
                pattern: found.pattern_index,
            };
            let bound = |key: &str| form.setting(key).and_then(|version| language.age(version));
            let current = bound("since").is_none_or(|first| first <= age)
                && bound("until").is_none_or(|last| age < last);
            let sound = match kind {
                "language" | "unlike" => true,
                "block" => !node.has_error(),
                "function" => !strange(node, &seen, language),
                _ => !node.has_error() && !strange(node, &seen, language),
            };
            if !current || !sound {
                continue;
            }
            let better = forms.get(&node.id()).is_none_or(|held| {
                (form.pattern, held.parts.len()) < (held.pattern, form.parts.len())
            });
            let before = if better {
                forms.insert(node.id(), form)
            } else {
                Some(form)
            };
            if let Some(before) = before.filter(|form| form.kind == "call") {
                calls.insert(node.id(), before);
            }
        }
        (forms, calls)
    }

    pub(super) fn read(
        tree: &'t Tree,
        query: &'static Query,
        language: &'t Language,
        age: usize,
        source: &'t str,
        starts: Vec<usize>,
        modules: Vec<Module>,
    ) -> Self {
        let mut forms: Forms<'t> = HashMap::new();
        let mut calls: Forms<'t> = HashMap::new();
        for (own, own_calls) in shared(tree.root_node(), |share| {
            Self::forms_in(tree, query, language, age, source, share)
        }) {
            forms.extend(own);
            calls.extend(own_calls);
        }
        let mut syntax = Self {
            forms,
            calls,
            own_copies: Cell::new(false),
            writers: RefCell::default(),
            plain_locals: RefCell::default(),
            passed: RefCell::default(),
            last_named: RefCell::default(),
            language,
            source,
            root: tree.root_node(),
            starts,
            inner: Vec::new(),
            names: HashMap::new(),
            binders: Vec::new(),
            modules: Modules::default(),
            found: Found::default(),
        };
        let mut names = HashMap::new();
        syntax.index(syntax.root, &mut names);
        syntax.names = names;
        syntax.inner = inner_attributes(syntax.root);
        if !language.binders.is_empty() {
            let mut binders = Vec::new();
            syntax.gather(syntax.root, false, &mut binders);
            syntax.binders = binders;
        }
        if !modules.is_empty() {
            syntax.read_imports(modules);
        }
        syntax
    }

    fn index(&self, node: Node<'t>, names: &mut Names<'t>) {
        if let Some(form) = self.form(node)
            && NAMED.contains(&form.kind)
        {
            for name in form.all("name").chain(form.part("path")) {
                let name = self.text(name).trim_matches('"');
                let name = name.rsplit('/').next().unwrap_or(name);
                names.entry(name).or_default().push((form.kind, node));
            }
        }
        for child in Self::children(node) {
            self.index(child, names);
        }
    }

    /// Whether the code writes this function for a type that has no plain name.
    pub(super) fn is_in_trait(function: Node<'t>) -> bool {
        let around = function.parent().and_then(|body| body.parent());
        around.is_some_and(|held| held.child_by_field_name("trait").is_some())
    }

    pub(super) fn named(&self, kind: &str, name: &str) -> Vec<Node<'t>> {
        let held = self.names.get(name).map_or(&[][..], Vec::as_slice);
        let held = held.iter().filter(|(held, _)| *held == kind);
        held.map(|(_, node)| *node).collect()
    }

    pub(super) fn every<'a>(&'a self, kind: &'a str) -> impl Iterator<Item = Node<'t>> + 'a {
        let held = self.names.values().flatten();
        let held = held.filter(move |(held, _)| *held == kind);
        held.map(|(_, node)| *node)
    }

    pub(super) fn part(&self, node: Node<'t>) -> usize {
        self.starts
            .partition_point(|start| *start <= node.start_byte())
    }

    pub(super) fn attributes_around(&self, own: Node<'t>) -> impl Iterator<Item = Node<'t>> + '_ {
        let part = self.part(own);
        self.inner.iter().copied().filter(move |node| {
            let holder = node.parent().unwrap_or(*node);
            let within = |inner: Node<'t>, outer: Node<'t>| {
                outer.start_byte() <= inner.start_byte() && inner.end_byte() <= outer.end_byte()
            };
            self.part(*node) == part && (within(own, holder) || within(*node, own))
        })
    }

    pub(super) fn first(&self, node: Node<'t>) -> bool {
        self.part(node) == 0
    }

    pub(super) fn form(&self, node: Node<'t>) -> Option<&Form<'t>> {
        self.forms.get(&node.id())
    }

    pub(super) fn own_call(&self, node: Node<'t>) -> Option<&Form<'t>> {
        self.calls.get(&node.id())
    }

    pub(super) fn reason(&self, node: Node<'t>) -> Option<&str> {
        let mut cursor = node.walk();
        self.language.reason(node.kind()).or_else(|| {
            node.children(&mut cursor)
                .find_map(|child| self.language.reason(child.kind()))
        })
    }

    pub(super) fn reason_within(&self, node: Node<'t>) -> Option<String> {
        let mut cursor = node.walk();
        node.children(&mut cursor)
            .filter(|child| node.child_by_field_name("body") != Some(*child))
            .find_map(|child| {
                self.language
                    .reason(child.kind())
                    .or_else(|| self.reason(child))
                    .map(str::to_string)
            })
    }

    pub(super) fn beside(&self, node: Node<'t>) -> impl Iterator<Item = Node<'t>> + '_ {
        std::iter::successors(node.prev_named_sibling(), Node::prev_named_sibling)
            .take_while(|held| held.is_extra() || self.language.around.contains_key(held.kind()))
            .filter(|held| !held.is_extra())
    }

    pub(super) fn text(&self, node: Node<'t>) -> &'t str {
        self.source.get(node.byte_range()).unwrap_or_default()
    }

    pub(super) fn after(&self, node: Node<'t>) -> &'t str {
        self.source.get(node.end_byte()..).unwrap_or_default()
    }

    /// The code from the start of `first` to the end of `last`.
    pub(super) fn between(&self, first: Node<'t>, last: Node<'t>) -> &'t str {
        let range = first.start_byte()..last.end_byte();
        self.source.get(range).unwrap_or_default()
    }

    /// Whether `node` copies a value, in code where a type decides itself what a copy is.
    fn is_copied(&self, node: Node<'t>) -> bool {
        let name = self.own_call(node).and_then(|form| form.part("name"));
        self.own_copies.get()
            && name.is_some_and(|name| matches!(self.text(name), "clone" | "cloned"))
    }

    pub(super) fn plain(&self, node: Node<'t>) -> Node<'t> {
        let mut node = node;
        while let Some(form) = self.form(node) {
            match form.part("value") {
                Some(inner) if form.kind == "group" && !self.is_copied(node) => node = inner,
                _ => break,
            }
        }
        node
    }

    pub(super) fn taken(form: &Form<'t>) -> Vec<Node<'t>> {
        form.part("parameters").map_or_else(Vec::new, |held| {
            let mut cursor = held.walk();
            let children = held.children(&mut cursor);
            children
                .filter(|child| !child.is_extra() && (child.is_named() || child.kind() == "_"))
                .collect()
        })
    }

    /// Whether the text of the files holds `text` somewhere.
    pub(super) fn writes_text(&self, text: &str) -> bool {
        self.source.contains(text)
    }

    pub(super) fn children(node: Node<'t>) -> Vec<Node<'t>> {
        let mut cursor = node.walk();
        node.named_children(&mut cursor)
            .filter(|child| !child.is_extra())
            .collect()
    }

    pub(super) fn within(&self, node: Node<'t>, visit: &mut impl FnMut(&Form<'t>)) {
        if let Some(form) = self.form(node) {
            visit(form);
        }
        for child in Self::children(node) {
            self.within(child, visit);
        }
    }
}

fn strange(node: Node<'_>, seen: &[Node<'_>], language: &Language) -> bool {
    let known: HashSet<usize> = seen.iter().map(Node::id).collect();
    strange_beside(node, seen, &known, language)
}

fn strange_beside(
    node: Node<'_>,
    seen: &[Node<'_>],
    known: &HashSet<usize>,
    language: &Language,
) -> bool {
    let mut cursor = node.walk();
    node.children(&mut cursor).any(|child| {
        if child.is_extra() || known.contains(&child.id()) {
            return false;
        }
        if !child.is_named() {
            return !language.words.iter().any(|word| word == child.kind());
        }
        let holds = |held: &Node<'_>| {
            child.start_byte() <= held.start_byte() && held.end_byte() <= child.end_byte()
        };
        !seen.iter().any(holds) || strange_beside(child, seen, known, language)
    })
}
