//! Two types of one name in different modules. Lean holds the types of a model side by side, so the
//! later one gets a name of its own, and so does each use that means it.

use std::collections::{
    BTreeMap,
    BTreeSet,
};

use tree_sitter::Node;

use super::{
    modules::words_of,
    syntax::Syntax,
};

const TYPES: [&str; 3] = ["record", "choice", "alias"];

struct Twin<'t> {
    name: &'t str,
    own: String,
    declared: Node<'t>,
}

fn declared<'t>(syntax: &Syntax<'t>, name: &str, at: usize) -> Option<Node<'t>> {
    let mut held = TYPES.iter().flat_map(|kind| syntax.named(kind, name));
    held.find(|node| node.start_byte() == at)
}

/// The path that ends in `node`, as the code or the import around it writes it.
fn path_to<'t>(syntax: &Syntax<'t>, node: Node<'t>) -> Option<String> {
    let part = |node: Node<'t>, name: &str| node.child_by_field_name(name);
    let text = |node: Node<'t>| syntax.text(node);
    let mut path = text(node).to_string();
    let mut below = node;
    while let Some(above) = below.parent() {
        match above.kind() {
            "scoped_identifier" | "scoped_type_identifier"
                if part(above, "name") == Some(below) =>
            {
                path = match part(above, "path") {
                    Some(before) => format!("{}::{path}", text(before)),
                    None => path,
                };
            }
            "scoped_use_list" => {
                if let Some(before) = part(above, "path").filter(|before| *before != below) {
                    path = format!("{}::{path}", text(before));
                }
            }
            "token_tree" => {
                let mut at = below.prev_sibling();
                while let Some(mark) = at.filter(|mark| mark.kind() == "::") {
                    let before = mark.prev_sibling()?;
                    path = format!("{}::{path}", text(before));
                    at = before.prev_sibling();
                }
                return Some(path);
            }
            "use_list" | "use_as_clause" => {}
            _ => return Some(path),
        }
        below = above;
    }
    Some(path)
}

impl<'t> Twin<'t> {
    /// What stands in the place of `node` when it means this type.
    fn given(&self, syntax: &Syntax<'t>, node: Node<'t>) -> Option<String> {
        let above = node.parent()?;
        let is = |field: &str| above.child_by_field_name(field) == Some(node);
        if above.start_byte() == self.declared.start_byte() && is("name") {
            return Some(self.own.clone());
        }
        if matches!(above.kind(), "enum_variant" | "type_item" | "use_as_clause") && !is("path") {
            return None;
        }
        let path = path_to(syntax, node)?;
        let from = syntax.module_of(node);
        let found = syntax.items(&TYPES, &from, &path);
        let mut around = std::iter::successors(Some(node), Node::parent);
        let imports = around.any(|above| above.kind() == "use_declaration");
        if !matches!(found.as_slice(), [only] if only.start_byte() == self.declared.start_byte()) {
            return None;
        }
        if !imports {
            let renamed = path == self.name && syntax.imported(&from, self.name).is_some();
            return (!renamed).then(|| self.own.clone());
        }
        let ends = match above.kind() {
            "use_list" | "use_declaration" => true,
            "scoped_identifier" => {
                let holder = above.parent().map(|holder| holder.kind());
                is("name") && matches!(holder, Some("use_list" | "use_declaration"))
            }
            _ => false,
        };
        Some(if ends {
            format!("{} as {}", self.own, self.name)
        } else {
            self.own.clone()
        })
    }
}

fn gather<'t>(
    syntax: &Syntax<'t>,
    node: Node<'t>,
    twins: &[Twin<'t>],
    found: &mut Vec<(usize, usize, String)>,
) {
    if matches!(node.kind(), "identifier" | "type_identifier") {
        let name = syntax.text(node);
        for twin in twins.iter().filter(|twin| twin.name == name) {
            if let Some(new) = twin.given(syntax, node) {
                found.push((node.start_byte(), node.end_byte(), new));
                return;
            }
        }
    }
    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        gather(syntax, child, twins, found);
    }
}

/// The other types that share a name with one of another module, unless a `pub use` passes that name
/// on. Each one but the first of its name
/// gets a name of its own at once, so that formal does not start again for each pair.
fn others<'t>(syntax: &Syntax<'t>, twins: &BTreeSet<(String, usize)>) -> Vec<(String, Node<'t>)> {
    let known: BTreeSet<&str> = twins.iter().map(|(name, _)| name.as_str()).collect();
    let mut held: BTreeMap<&str, Vec<Node<'t>>> = BTreeMap::new();
    for kind in ["record", "choice"] {
        for node in syntax.every(kind) {
            if let Some(name) = node.child_by_field_name("name") {
                held.entry(syntax.text(name)).or_default().push(node);
            }
        }
    }
    let passed = syntax.passed_on();
    held.retain(|name, nodes| {
        let modules = nodes.iter().map(|node| syntax.module_of(*node));
        let apart: BTreeSet<_> = modules.collect();
        nodes.len() > 1
            && apart.len() == nodes.len()
            && !known.contains(name)
            && !passed.contains(name)
    });
    let mut found = Vec::new();
    for (name, mut nodes) in held {
        nodes.sort_by_key(Node::start_byte);
        let later = nodes.into_iter().skip(1);
        found.extend(later.map(|node| (name.to_string(), node)));
    }
    found
}

/// `source` where each of `twins` has a name of its own: a name, and the place that declares it.
pub(super) fn told_apart<'t>(
    syntax: &Syntax<'t>,
    source: &str,
    twins: &BTreeSet<(String, usize)>,
) -> Option<String> {
    let words: BTreeSet<&str> = words_of(source).collect();
    let mut held: Vec<Twin<'t>> = Vec::new();
    let mut wanted = Vec::new();
    for (name, at) in twins {
        wanted.push((name.clone(), declared(syntax, name, *at)?));
    }
    wanted.extend(others(syntax, twins));
    for (name, declared) in wanted {
        let mut names = (2..).map(|number| format!("{name}_{number}"));
        let own = names.find(|own| {
            !words.contains(own.as_str()) && !held.iter().any(|twin| twin.own == *own)
        })?;
        held.push(Twin {
            name: syntax.text(declared.child_by_field_name("name")?),
            own,
            declared,
        });
    }
    let mut found = Vec::new();
    gather(syntax, syntax.root, &held, &mut found);
    let mut text = source.to_string();
    for (from, to, new) in found.iter().rev() {
        text.replace_range(*from..*to, new);
    }
    (!found.is_empty()).then_some(text)
}
