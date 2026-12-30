//! An `impl` for a type that the code names through an alias. Rust gives it to the type itself, so
//! formal writes that type in its place. When it cannot, the `impl` gets a type that formal does not
//! read and that names the real one. Then no call of the real type overlooks the `impl`.

use std::collections::HashSet;

use tree_sitter::Node;

use super::{
    modules::words_of,
    syntax::Syntax,
};

const KINDS: [&str; 4] = ["alias", "record", "choice", "shortened"];

/// The most aliases that formal follows from one type.
const DEEPEST: usize = 8;

fn head<'t>(syntax: &Syntax<'t>, ty: Node<'t>) -> Option<&'t str> {
    let ty = match ty.kind() {
        "generic_type" => ty.child_by_field_name("type")?,
        _ => ty,
    };
    let named = matches!(ty.kind(), "type_identifier" | "scoped_type_identifier");
    named.then(|| syntax.text(ty))
}

/// The type behind the alias that `ty` names. It is an error when formal cannot write that type
/// there. The error holds the names of the types on the way.
fn behind<'t>(syntax: &Syntax<'t>, ty: Node<'t>) -> Option<Result<String, Vec<&'t str>>> {
    let place = syntax.module_of(ty);
    let mut at = ty;
    let mut met = vec![syntax.text(ty)];
    for _ in 0..DEEPEST {
        let from = syntax.module_of(at);
        let path = head(syntax, at).unwrap_or_default();
        let found = match path {
            "" => Vec::new(),
            path => syntax.items(&KINDS, &from, path),
        };
        let aliases = found.iter().filter(|node| node.kind() == "type_item");
        let aliases: Vec<Node<'t>> = aliases.copied().collect();
        let (own, [alias]) = (found.len() == 1, aliases.as_slice()) else {
            if !aliases.is_empty() {
                let held = aliases.iter().map(|alias| syntax.text(*alias));
                met.extend(held.flat_map(words_of));
                return Some(Err(met));
            }
            if at == ty {
                return None;
            }
            let text = syntax.text(at);
            let bare = head(syntax, at).is_none() || at.kind() != "generic_type";
            return Some(match found.as_slice() {
                _ if from == place => Ok(text.to_string()),
                [only] if bare => {
                    let mut path = syntax.module_of(*only);
                    path[0] = "crate".to_string();
                    let name = only.child_by_field_name("name");
                    path.push(name.map_or(text, |name| syntax.text(name)).to_string());
                    Ok(path.join("::"))
                }
                [] if at.kind() == "primitive_type" => Ok(text.to_string()),
                _ => Err(met),
            });
        };
        let held = alias.child_by_field_name("type")?;
        met.extend(words_of(syntax.text(held)));
        if !own
            || at.kind() == "generic_type"
            || alias.child_by_field_name("type_parameters").is_some()
        {
            return Some(Err(met));
        }
        at = held;
    }
    Some(Err(met))
}

fn gather<'t>(node: Node<'t>, kind: &str, found: &mut Vec<Node<'t>>) {
    if node.kind() == kind {
        found.push(node);
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if !matches!(child.kind(), "function_item" | "macro_invocation") {
            gather(child, kind, found);
        }
    }
}

/// `source` where each `impl` for an alias is one for the type behind it.
pub(super) fn aliased(syntax: &Syntax<'_>, source: &str) -> Option<String> {
    let known = syntax.every("alias").chain(syntax.every("shortened"));
    let known = known.filter_map(|node| node.child_by_field_name("name"));
    let known: HashSet<&str> = known.map(|name| syntax.text(name)).collect();
    if known.is_empty() {
        return None;
    }
    let mut owners = Vec::new();
    gather(syntax.root, "impl_item", &mut owners);
    let mut text = source.to_string();
    let mut changed = false;
    for owner in owners.into_iter().rev() {
        let Some(ty) = owner.child_by_field_name("type") else {
            continue;
        };
        let name = head(syntax, ty).and_then(|name| name.rsplit("::").next());
        if !name.is_some_and(|name| known.contains(name.trim())) {
            continue;
        }
        let new = match behind(syntax, ty) {
            None => continue,
            Some(Ok(new)) => new,
            Some(Err(met)) => {
                let names: Vec<&str> = met.into_iter().flat_map(words_of).collect();
                format!("fn({})", names.join(", "))
            }
        };
        text.replace_range(ty.byte_range(), &new);
        changed = true;
    }
    changed.then_some(text)
}
