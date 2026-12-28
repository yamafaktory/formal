//! Whether a name still holds what the file defined, or other code can change it.

use tree_sitter::Node;

use super::syntax::Syntax;

impl<'t> Syntax<'t> {
    pub(super) fn altered(&self, name: &str, own: Node<'t>) -> Option<String> {
        let mut above = own.parent();
        while let Some(node) = above {
            if self.form(node).is_some_and(|form| form.kind == "function") {
                return Some(format!("`{name}` is inside another function"));
            }
            above = node.parent();
        }
        let mut beside = own.prev_named_sibling();
        while let Some(node) = beside {
            match self.language.around.get(node.kind()) {
                Some(harmless) => {
                    let text = self.text(node);
                    let word = text
                        .trim_start_matches(|letter: char| !letter.is_alphanumeric())
                        .split(|letter: char| {
                            !(letter.is_alphanumeric() || matches!(letter, '_' | ':' | '.'))
                        })
                        .next();
                    if !harmless.iter().any(|held| Some(held.as_str()) == word) {
                        return Some(format!("`{text}` can change what `{name}` means"));
                    }
                }
                None if node.is_extra() => {}
                None => break,
            }
            beside = node.prev_named_sibling();
        }
        self.rebound(name, Some(own))
    }

    pub(super) fn rebound(&self, name: &str, own: Option<Node<'t>>) -> Option<String> {
        self.binder(self.root, name, own, false).map(|node| {
            format!(
                "line {} can give `{name}` another value",
                node.start_position().row + 1
            )
        })
    }

    pub(super) fn dynamic(&self) -> bool {
        !self.language.binders.is_empty()
    }

    fn binder(
        &self,
        node: Node<'t>,
        name: &str,
        own: Option<Node<'t>>,
        inside: bool,
    ) -> Option<Node<'t>> {
        if own != Some(node)
            && let Some(scope) = self.language.binders.get(node.kind())
        {
            let binds = match scope.as_str() {
                "file" => self.targets(node, name),
                "all" => !inside && own.is_none_or(|own| own.start_byte() < node.start_byte()),
                _ => !inside && self.targets(node, name),
            };
            if binds {
                return Some(node);
            }
        }
        let inside = inside || self.form(node).is_some_and(|form| form.kind == "function") || {
            let functions = &self.language.functions;
            functions.iter().any(|kind| kind == node.kind())
        };
        Self::children(node)
            .into_iter()
            .find_map(|child| self.binder(child, name, own, inside))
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

    fn mentions(&self, node: Node<'t>, name: &str) -> bool {
        if node.named_child_count() == 0 {
            return self.text(node) == name;
        }
        Self::children(node)
            .into_iter()
            .any(|child| self.mentions(child, name))
    }
}
