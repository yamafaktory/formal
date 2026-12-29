//! The values that run code of their own when they go away.

use tree_sitter::Node;

use super::{
    outside::WITH,
    syntax::Syntax,
    translate::{
        Translator,
        refusal,
    },
    types::Type,
};

const DROP: &str = "drop";

/// The calls that only wrap the value that they take.
const WRAPS: [&str; 5] = ["Err", "Ok", "Some", "Box::new", "Self"];

fn last(name: &str) -> &str {
    let plain = name.split(WITH).next().unwrap_or(name);
    let plain = plain.split('<').next().unwrap_or(plain);
    plain.rsplit("::").next().unwrap_or(plain).trim()
}

fn inner(node: Node<'_>) -> Option<Node<'_>> {
    let mut cursor = node.walk();
    let held: Vec<Node<'_>> = node.named_children(&mut cursor).collect();
    held.into_iter()
        .rfind(|child| !matches!(child.kind(), "line_comment" | "block_comment"))
}

fn leaves_early(node: Node<'_>) -> bool {
    matches!(
        node.kind(),
        "return_expression" | "try_expression" | "macro_invocation"
    ) || Syntax::children(node).into_iter().any(leaves_early)
}

impl<'t> Translator<'_, 't> {
    /// The names of the types that the code gives a `drop` with something in it.
    pub(super) fn dropping_types(&self) -> Vec<&'t str> {
        if !self.checked() {
            return Vec::new();
        }
        let functions = self.syntax.named("function", DROP);
        let own = functions.into_iter().filter(|function| {
            let body = function.child_by_field_name("body");
            self.trait_of(*function).as_deref() == Some("Drop")
                && body.is_some_and(|body| inner(body).is_some())
        });
        own.filter_map(|function| Some(last(self.syntax.text(self.owner(function)?))))
            .collect()
    }

    fn drops(&self, ty: &Type) -> bool {
        if self.dropping.is_empty() {
            return false;
        }
        let ty = self
            .types
            .settled(ty, self.integer)
            .unwrap_or_else(|| self.types.head(ty));
        self.drops_in(&ty)
    }

    fn drops_in(&self, ty: &Type) -> bool {
        let named = |name: &str| self.dropping.contains(&last(name));
        match ty {
            Type::Outside(name) | Type::Itself(name) => named(name),
            Type::Shape(shape) => {
                let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                named(&shape.name)
                    || fields.any(|(_, ty)| self.drops_in(ty))
                    || shape.arguments.iter().any(|ty| self.drops_in(ty))
            }
            Type::Named(name, inner) => named(name) || self.drops_in(inner),
            Type::Option(inner)
            | Type::List(inner)
            | Type::Array(inner, _)
            | Type::Set(inner, _) => self.drops_in(inner),
            Type::Result(a, b) | Type::Map(a, b, _) => self.drops_in(a) || self.drops_in(b),
            Type::Tuple(parts) => parts.iter().any(|part| self.drops_in(part)),
            _ => false,
        }
    }

    /// Remembers that the function holds a value whose `drop` runs before the function returns. No
    /// model of the function is right then, not even one with unknown parts.
    pub(super) fn owns(&self, node: Node<'t>, ty: &Type) {
        if self.drops(ty) && !self.is_handed_back(node) {
            self.runs_drop(node);
        }
    }

    /// Remembers the same for a value that the code replaces or takes out of a place.
    pub(super) fn replaces(&self, node: Node<'t>, ty: &Type) {
        if self.drops(ty) {
            self.runs_drop(node);
        }
    }

    fn runs_drop(&self, node: Node<'t>) {
        let mut dropped = self.reach.dropped.borrow_mut();
        dropped.get_or_insert_with(|| {
            refusal(
                node,
                "the code decides itself what happens when this value goes away",
            )
        });
    }

    pub(super) fn owns_parameters(&self, function: Node<'t>, parameters: &[(&'t str, Type)]) {
        let Some(list) = function.child_by_field_name("parameters") else {
            return;
        };
        for child in Syntax::children(list) {
            let ty = child.child_by_field_name("type").unwrap_or(child);
            if self.syntax.text(ty).trim_start().starts_with('&') {
                continue;
            }
            let name = child
                .child_by_field_name("pattern")
                .map_or("self", |name| self.syntax.text(name));
            let held = parameters.iter().find(|(held, _)| *held == name);
            let body = function.child_by_field_name("body");
            if held.is_some_and(|(_, ty)| self.drops(ty))
                && !body.is_some_and(|body| self.gives_at_end(body, name))
            {
                self.runs_drop(child);
            }
        }
    }

    /// Whether the body gives back the value `name` at its end and nowhere stops before.
    fn gives_at_end(&self, body: Node<'t>, name: &str) -> bool {
        let Some(mut end) = inner(body) else {
            return false;
        };
        while end.kind() == "call_expression" {
            let wraps = end
                .child_by_field_name("function")
                .is_some_and(|name| WRAPS.contains(&self.syntax.text(name)));
            let held = end.child_by_field_name("arguments").and_then(inner);
            let Some(held) = held.filter(|_| wraps) else {
                return false;
            };
            end = held;
        }
        self.syntax.text(end) == name && !leaves_early(body)
    }

    /// Whether the function gives back the value that `node` makes.
    fn is_handed_back(&self, node: Node<'t>) -> bool {
        let mut below = node;
        while let Some(above) = below.parent() {
            let ends = inner(above) == Some(below);
            let goes_on = match above.kind() {
                "function_item" => return true,
                "let_declaration" => {
                    let name = above.child_by_field_name("pattern");
                    let body = above.parent().filter(|body| {
                        let around = body.parent();
                        around.is_some_and(|around| around.kind() == "function_item")
                    });
                    return name.is_some_and(|name| {
                        body.is_some_and(|body| self.gives_at_end(body, self.syntax.text(name)))
                    });
                }
                "block" | "match_block" | "else_clause" => ends || above.kind() == "match_block",
                "expression_statement" => !self.syntax.text(above).ends_with(';'),
                "if_expression" => above.child_by_field_name("condition") != Some(below),
                "match_expression" => above.child_by_field_name("value") != Some(below),
                "match_arm" => above.child_by_field_name("value") == Some(below),
                "return_expression"
                | "parenthesized_expression"
                | "field_initializer"
                | "field_initializer_list"
                | "struct_expression"
                | "tuple_expression" => !leaves_early(above) || above.kind() == "return_expression",
                "arguments" => above.parent().is_some_and(|call| {
                    let name = call.child_by_field_name("function");
                    name.is_some_and(|name| {
                        let name = self.syntax.text(name);
                        WRAPS.contains(&name) || self.declares(last(name))
                    })
                }),
                "call_expression" => true,
                _ => false,
            };
            if !goes_on {
                return false;
            }
            below = above;
        }
        false
    }
}
