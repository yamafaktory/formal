//! Where a path of the file leads, so that a name counts as a library one only when the file imports
//! it from the library.

use std::collections::{
    HashMap,
    HashSet,
};

use tree_sitter::Node;

use super::names::children;

#[derive(Default)]
pub(super) struct Paths {
    /// The whole path of each imported name, or `None` when two imports give it different ones.
    imported: HashMap<String, Option<String>>,
    declared: HashSet<String>,
}

impl Paths {
    pub(super) fn of(root: Node<'_>, text: &str) -> Self {
        let mut paths = Self::default();
        let mut left = vec![root];
        while let Some(node) = left.pop() {
            if node.kind() == "use_declaration" {
                if let Some(argument) = node.child_by_field_name("argument") {
                    paths.import(argument, text, "");
                }
                continue;
            }
            let is_item = node.kind().ends_with("_item") || node.kind() == "macro_definition";
            if let Some(name) = node.child_by_field_name("name").filter(|_| is_item) {
                paths.declared.insert(text[name.byte_range()].to_string());
            }
            left.extend(children(node));
        }
        paths
    }

    fn import(&mut self, node: Node<'_>, text: &str, before: &str) {
        let of = |node: Node<'_>| &text[node.byte_range()];
        let part = |name: &str| node.child_by_field_name(name);
        let joined = |path: &str| match (before, path) {
            ("", path) => path.to_string(),
            (before, "self") => before.to_string(),
            (before, path) => format!("{before}::{path}"),
        };
        match node.kind() {
            "use_list" => {
                for child in children(node) {
                    self.import(child, text, before);
                }
            }
            "scoped_use_list" => {
                let before = part("path").map_or(before.to_string(), |path| joined(of(path)));
                if let Some(list) = part("list") {
                    self.import(list, text, &before);
                }
            }
            "use_as_clause" => {
                if let (Some(path), Some(alias)) = (part("path"), part("alias")) {
                    self.add(of(alias), joined(of(path)));
                }
            }
            "use_wildcard" => {}
            _ => {
                let path = joined(of(node));
                let name = path.rsplit("::").next().unwrap_or_default().to_string();
                self.add(&name, path);
            }
        }
    }

    fn add(&mut self, name: &str, path: String) {
        self.imported
            .entry(name.to_string())
            .and_modify(|held| {
                if held.as_ref() != Some(&path) {
                    *held = None;
                }
            })
            .or_insert(Some(path));
    }

    pub(super) fn declares(&self, name: &str) -> bool {
        self.declared.contains(name)
    }

    /// The whole path of `path` in the library or in Tokio, without its type arguments.
    pub(super) fn library(&self, path: &str) -> Option<String> {
        let path = path.split("::<").next().unwrap_or(path);
        let (first, rest) = path.split_once("::").unwrap_or((path, ""));
        if self.declares(first) {
            return None;
        }
        let start = match first {
            "std" | "tokio" => first.to_string(),
            "core" => "std".to_string(),
            _ => self.imported.get(first)?.clone()?,
        };
        let whole = if rest.is_empty() {
            start
        } else {
            format!("{start}::{rest}")
        };
        let whole = whole.replacen("core::", "std::", usize::from(whole.starts_with("core::")));
        let known = whole.starts_with("std::") || whole.starts_with("tokio::");
        known.then_some(whole)
    }
}
