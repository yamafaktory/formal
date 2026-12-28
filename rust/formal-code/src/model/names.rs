//! Whether a name still holds what the file defined, or other code can change it.

use tree_sitter::Node;

use super::{
    modules::BURIED,
    syntax::{
        Binder,
        Syntax,
    },
};

impl<'t> Syntax<'t> {
    pub(super) fn altered(&self, name: &str, own: Node<'t>) -> Option<String> {
        let mut above = own.parent();
        while let Some(node) = above {
            let buried = || self.module_of(own).iter().any(|word| word == BURIED);
            if self.form(node).is_some_and(|form| form.kind == "function")
                && (!self.has_modules() || buried())
            {
                return Some(format!("`{name}` is inside another function"));
            }
            above = node.parent();
        }
        for node in self.beside(own).chain(self.attributes_around(own)) {
            let text = self.text(node);
            if !self.language.harmless(node.kind(), text) {
                return Some(format!("`{text}` can change what `{name}` means"));
            }
        }
        self.rebound(name, Some(own))
    }

    pub(super) fn rebound(&self, name: &str, own: Option<Node<'t>>) -> Option<String> {
        self.binder(name, own).map(|node| {
            format!(
                "line {} can give `{name}` another value",
                node.start_position().row + 1
            )
        })
    }

    pub(super) fn dynamic(&self) -> bool {
        !self.language.binders.is_empty()
    }

    fn binder(&self, name: &str, own: Option<Node<'t>>) -> Option<Node<'t>> {
        let mut held = self.binders.iter();
        let found = held.find(|(node, scope, inside)| {
            own != Some(*node)
                && match *scope {
                    "file" => self.targets(*node, name),
                    "all" => !inside && own.is_none_or(|own| own.start_byte() < node.start_byte()),
                    _ => !inside && self.targets(*node, name),
                }
        });
        found.map(|(node, ..)| *node)
    }

    pub(super) fn gather(&self, node: Node<'t>, inside: bool, found: &mut Vec<Binder<'t>>) {
        if let Some(scope) = self.language.binders.get(node.kind()) {
            found.push((node, scope, inside));
        }
        let inside = inside || self.form(node).is_some_and(|form| form.kind == "function") || {
            let functions = &self.language.functions;
            functions.iter().any(|kind| kind == node.kind())
        };
        for child in Self::children(node) {
            self.gather(child, inside, found);
        }
    }

    fn targets(&self, node: Node<'t>, name: &str) -> bool {
        let mut cursor = node.walk();
        if !cursor.goto_first_child() {
            return false;
        }
        loop {
            let read = cursor
                .field_name()
                .is_some_and(|field| self.language.reads.iter().any(|held| held == field));
            if !read && self.mentions(cursor.node(), name) {
                return true;
            }
            if !cursor.goto_next_sibling() {
                return false;
            }
        }
    }

    pub(super) fn mentions(&self, node: Node<'t>, name: &str) -> bool {
        if node.named_child_count() == 0 {
            return self.text(node) == name;
        }
        Self::children(node)
            .into_iter()
            .any(|child| self.mentions(child, name))
    }
}
