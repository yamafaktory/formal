//! An `impl` for a type that the code names through an alias. Rust gives it to the type itself, so
//! formal writes that type in its place. When it cannot, the `impl` gets a type that formal does not
//! read and that names the real one. Then no call of the real type overlooks the `impl`.

use std::collections::HashSet;

use tree_sitter::Node;

use super::{
    modules::{
        BODY,
        words_of,
    },
    syntax::Syntax,
};

const KINDS: [&str; 4] = ["alias", "record", "choice", "shortened"];

fn head<'t>(syntax: &Syntax<'t>, ty: Node<'t>) -> Option<&'t str> {
    let ty = match ty.kind() {
        "generic_type" => ty.child_by_field_name("type")?,
        _ => ty,
    };
    let named = matches!(ty.kind(), "type_identifier" | "scoped_type_identifier");
    named.then(|| syntax.text(ty))
}

/// The path of a type of the code. There is none for a type inside a body.
fn whole<'t>(syntax: &Syntax<'t>, item: Node<'t>) -> Option<String> {
    let mut path = syntax.module_of(item);
    if path.iter().any(|name| name.starts_with(BODY)) {
        return None;
    }
    path[0] = "crate".to_string();
    let name = item.child_by_field_name("name");
    path.extend(name.map(|name| syntax.text(name).to_string()));
    Some(path.join("::"))
}

/// The type behind the alias that `ty` names. It is an error when formal cannot write that type
/// there. The error holds the names of the types on the way.
fn behind<'t>(
    syntax: &Syntax<'t>,
    aliases: &[Node<'t>],
    ty: Node<'t>,
) -> Option<Result<String, Vec<&'t str>>> {
    let place = syntax.module_of(ty);
    let mut at = ty;
    let mut met = vec![syntax.text(ty)];
    let mut followed: Vec<Node<'t>> = Vec::new();
    loop {
        let from = syntax.module_of(at);
        let path = head(syntax, at).unwrap_or_default();
        let found = match path {
            "" => Vec::new(),
            path => syntax.items(&KINDS, &from, path),
        };
        let is_read = !found.is_empty();
        let name = path.rsplit("::").next().map(str::trim);
        let named = |node: &Node<'t>| {
            let own = node.child_by_field_name("name");
            !is_read && own.map(|own| syntax.text(own)) == name
        };
        let unread = aliases.iter().filter(|node| named(node));
        let aliases = found.iter().filter(|node| node.kind() == "type_item");
        let aliases: Vec<Node<'t>> = aliases.chain(unread).copied().collect();
        let (own, &[alias]) = (found.len() == 1, aliases.as_slice()) else {
            if !aliases.is_empty() {
                let held = aliases.iter().map(|alias| syntax.text(*alias));
                met.extend(held.flat_map(words_of));
                return Some(Err(met));
            }
            let text = syntax.text(at);
            let renamed = found.iter().any(|node| {
                let own = node.child_by_field_name("name");
                own.map(|own| syntax.text(own)) != name
            });
            if at == ty {
                let [only] = found.as_slice() else {
                    return renamed.then_some(Err(met));
                };
                let new = whole(syntax, *only);
                let new = new.map(|new| format!("{new}{}", &text[path.len()..]));
                return renamed.then(|| new.ok_or(met));
            }
            let bare = head(syntax, at).is_none() || at.kind() != "generic_type";
            return Some(match found.as_slice() {
                _ if from == place && !renamed => Ok(text.to_string()),
                [only] if bare => whole(syntax, *only).ok_or(met),
                [] if at.kind() == "primitive_type" => Ok(text.to_string()),
                _ => Err(met),
            });
        };
        let held = alias.child_by_field_name("type")?;
        met.extend(words_of(syntax.text(held)));
        if !own
            || followed.contains(&alias)
            || at.kind() == "generic_type"
            || alias.child_by_field_name("type_parameters").is_some()
        {
            return Some(Err(met));
        }
        followed.push(alias);
        at = held;
    }
}

fn gather<'t>(node: Node<'t>, kind: &str, found: &mut Vec<Node<'t>>) {
    if node.kind() == kind {
        found.push(node);
    }
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() != "macro_invocation" {
            gather(child, kind, found);
        }
    }
}

/// `source` where each `impl` for an alias is one for the type behind it.
pub(super) fn aliased(syntax: &Syntax<'_>, source: &str) -> Option<String> {
    let is_apart = |held: &str| source.contains(held);
    if !["type ", " as ", "for (", "impl ("]
        .into_iter()
        .any(is_apart)
    {
        return None;
    }
    let mut aliases = Vec::new();
    gather(syntax.root, "type_item", &mut aliases);
    let mut renames = Vec::new();
    gather(syntax.root, "use_as_clause", &mut renames);
    let names = aliases.iter().map(|node| (node, "name"));
    let names = names.chain(renames.iter().map(|node| (node, "alias")));
    let known = names.filter_map(|(node, part)| node.child_by_field_name(part));
    let known: HashSet<&str> = known.map(|name| syntax.text(name)).collect();
    let mut owners = Vec::new();
    gather(syntax.root, "impl_item", &mut owners);
    let mut text = source.to_string();
    let mut changed = false;
    for owner in owners.into_iter().rev() {
        let Some(mut ty) = owner.child_by_field_name("type") else {
            continue;
        };
        let place = ty.byte_range();
        while ty.kind() == "tuple_type"
            && !syntax.text(ty).trim_end_matches([')', ' ']).ends_with(',')
            && let [inner] = Syntax::children(ty)[..]
        {
            ty = inner;
        }
        let name = head(syntax, ty).and_then(|name| name.rsplit("::").next());
        let is_known = name.is_some_and(|name| known.contains(name.trim()));
        let new = match is_known.then(|| behind(syntax, &aliases, ty)).flatten() {
            None if ty.byte_range() == place => continue,
            None => syntax.text(ty).to_string(),
            Some(Ok(new)) => new,
            Some(Err(met)) => {
                let names: Vec<&str> = met.into_iter().flat_map(words_of).collect();
                format!("fn({})", names.join(", "))
            }
        };
        text.replace_range(place, &new);
        changed = true;
    }
    changed.then_some(text)
}
