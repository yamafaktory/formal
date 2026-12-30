//! A macro that builds code from a template, as a call that gets the template as text and each
//! value that the template names.

use tree_sitter::Node;

use super::macros::interpolated;

/// Each such macro, and the crate that it comes from.
const TEMPLATES: [(&str, &str); 4] = [
    ("quote", "quote"),
    ("quote_spanned", "quote"),
    ("parse_quote", "syn"),
    ("parse_quote_spanned", "syn"),
];
const SPANNED: &str = "_spanned";

fn raw(text: &str) -> String {
    let runs = text.split('"').skip(1);
    let longest = runs.map(|rest| rest.len() - rest.trim_start_matches('#').len());
    let marks = "#".repeat(longest.max().unwrap_or(0) + 1);
    format!("r{marks}\"{text}\"{marks}")
}

pub(super) fn quoted(node: Node<'_>, source: &str) -> Option<String> {
    let path = node.child_by_field_name("macro")?;
    let path = source[path.byte_range()].trim();
    let path = path.trim_start_matches("::");
    let name = path.rsplit("::").next()?;
    let (name, home) = TEMPLATES.into_iter().find(|(held, _)| *held == name)?;
    let imported = [format!("use {home}::"), format!("extern crate {home};")];
    let known = match path.rsplit_once("::") {
        Some((from, _)) => from == home,
        None => imported.iter().any(|import| source.contains(import)),
    };
    let own = [format!("macro_rules! {name} "), format!("fn {name}(")];
    if !known || own.iter().any(|own| source.contains(own)) {
        return None;
    }
    let mut cursor = node.walk();
    let body = node.named_children(&mut cursor).last()?;
    let body = source[body.byte_range()].trim();
    let body = body.get(1..body.len().checked_sub(1)?)?;
    let (span, template) = if name.ends_with(SPANNED) {
        let (span, template) = body.split_once("=>")?;
        (format!("{}, ", span.trim()), template)
    } else {
        (String::new(), body)
    };
    let names = interpolated(template)?;
    let mut call = format!("{path}({span}{}", raw(template));
    for name in names {
        call.push_str(", &");
        call.push_str(&name);
    }
    call.push(')');
    Some(call)
}
