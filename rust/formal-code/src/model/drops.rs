//! The values that run code of their own when they go away.

use std::collections::HashSet;

use tree_sitter::Node;

use super::{
    modules::words_of,
    outside::WITH,
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        refusal,
    },
    types::Type,
};

const DROP: &str = "drop";

/// The types of the library that can share a value, or change one that is lent.
const SHARED: [&str; 12] = [
    "Arc",
    "Cell",
    "LazyLock",
    "Mutex",
    "OnceCell",
    "OnceLock",
    "Rc",
    "RefCell",
    "RwLock",
    "UnsafeCell",
    "Weak",
    "dyn",
];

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
            body.is_some_and(|body| inner(body).is_some())
        });
        let renamed = self.syntax.names_of("Drop");
        let types = own.filter_map(|function| {
            let holder = function.parent()?.parent()?;
            let from = holder.child_by_field_name("trait")?;
            let is_drop = renamed.contains(&last(self.syntax.text(from)));
            holder.child_by_field_name("type").filter(|_| is_drop)
        });
        let names = types.flat_map(|ty| match ty.kind() {
            "function_type" => words_of(self.syntax.text(ty)).collect(),
            _ => vec![last(self.syntax.text(ty))],
        });
        names.collect()
    }

    pub(super) fn drops(&self, ty: &Type) -> bool {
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

    /// Remembers that the function holds a value whose `drop` runs before the function returns. An
    /// open model runs unknown code before each `return` then. When the value can reach another one,
    /// no model of the function is right.
    pub(super) fn owns(&self, node: Node<'t>, ty: &Type) {
        if self.drops(ty) && !self.is_handed_back(node) {
            self.runs_drop(node, ty, self.frame.function);
        }
    }

    /// Remembers the same for a value that the code replaces or takes out of a place.
    pub(super) fn replaces(&self, node: Node<'t>, ty: &Type) {
        if self.drops(ty) {
            self.runs_drop(node, ty, self.frame.function);
        }
    }

    fn runs_drop(&self, node: Node<'t>, ty: &Type, function: usize) {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let constant = around.all(|node| node.kind() != "function_item");
        let function = if function == 0 {
            self.calling.last().copied().unwrap_or(0)
        } else {
            function
        };
        let apart = || constant || !self.is_risky(node) && self.reaches_nothing(ty);
        if self.reach.open
            && function != 0
            && (apart() || self.lends_nothing(node) || self.loosens(node, function))
        {
            let mut endings = self.reach.endings.borrow_mut();
            let kinds = self
                .dropping
                .iter()
                .filter(|name| self.holds_type(ty, name));
            endings.extend(kinds.map(|name| (function, (*name).to_string())));
            return;
        }
        let mut dropped = self.reach.dropped.borrow_mut();
        dropped.get_or_insert_with(|| {
            refusal(
                node,
                "the code decides itself what happens when this value goes away",
            )
        });
    }

    /// Remembers the types with a `drop` that an unknown answer of `node` can have. The names in
    /// `node`, and those in the declarations that they name, tell which ones.
    pub(super) fn hides_drop(&self, node: Node<'t>, wanted: bool) {
        let kept = wanted || node.kind() == "let_declaration";
        if !kept || self.dropping.is_empty() || self.is_handed_back(node) {
            return;
        }
        let mut seen: HashSet<&'t str> = HashSet::new();
        let mut waiting = self.words_of(node);
        while let Some(word) = waiting.pop() {
            if !seen.insert(word) {
                continue;
            }
            let kinds = ["record", "choice"].iter();
            let types = kinds.flat_map(|kind| self.syntax.named(kind, word));
            waiting.extend(types.flat_map(|own| self.words_of(own)));
            for function in self.syntax.named("function", word) {
                let answer = function.child_by_field_name("return_type");
                let answer = answer.map_or_default(|answer| self.words_of(answer));
                if answer.contains(&"Self") {
                    waiting.extend(self.owner(function).map(|own| last(self.syntax.text(own))));
                }
                waiting.extend(answer);
            }
        }
        let own = self.dropping.iter().filter(|name| seen.contains(*name));
        let mut endings = self.reach.endings.borrow_mut();
        endings.extend(own.map(|name| (self.frame.function, (*name).to_string())));
    }

    fn words_of(&self, node: Node<'t>) -> Vec<&'t str> {
        let text = self.syntax.text(node);
        let words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
        words.filter(|word| !word.is_empty()).collect()
    }

    /// Whether the model can follow what the `drop` of the value that `node` makes changes. Each
    /// value that the function lends gets an unknown one before each later use.
    fn loosens(&self, node: Node<'t>, function: usize) -> bool {
        self.lent_by_name(node)
            .is_some_and(|names| self.loosen_all(node, function, &names))
    }

    /// Runs the `drop` of each type that the function lets go, as code that nothing is known about.
    /// One unknown step stands for all of them, because several would say no more than one.
    /// The code can stop. It changes no value of the function, because the value reaches none.
    pub(super) fn ends_values(&mut self, node: Node<'t>) -> Outcome<()> {
        let function = self.frame.function;
        let endings = self.reach.endings.borrow();
        let own = endings.iter().filter(|(held, _)| *held == function);
        let own: Vec<String> = own.map(|(_, name)| name.clone()).collect();
        drop(endings);
        let whole = match own.as_slice() {
            [] => return Ok(()),
            [name] => format!("{name}::drop{WITH}the code that runs when it goes away"),
            names => format!(
                "drops{WITH}the code that runs when a value of these types goes away: {}",
                names.join(", ")
            ),
        };
        self.asked(node, whole, &[], Some(Type::Unit), true)?;
        Ok(())
    }

    fn holds_type(&self, ty: &Type, name: &str) -> bool {
        let mut held = Vec::new();
        self.own_types(ty, &mut held);
        held.iter().any(|held| last(held) == name)
    }

    /// The names of the types in `ty`, with those in the fields of each.
    fn own_types(&self, ty: &Type, found: &mut Vec<String>) {
        let ty = self
            .types
            .settled(ty, self.integer)
            .unwrap_or_else(|| self.types.head(ty));
        match &ty {
            Type::Outside(name) | Type::Itself(name) | Type::Named(name, _) => {
                found.push(name.to_string());
            }
            Type::Shape(shape) if !found.contains(&shape.name) => {
                found.push(shape.name.clone());
                let fields = shape.variants.iter().flat_map(|variant| &variant.fields);
                for (_, ty) in fields {
                    self.own_types(ty, found);
                }
            }
            _ => {}
        }
        let _ = ty.with_parts(&mut |part| {
            self.own_types(part, found);
            Some(part.clone())
        });
    }

    /// Whether no value of the type `ty` holds a reference, a pointer or a value that it shares.
    fn reaches_nothing(&self, ty: &Type) -> bool {
        let mut held = Vec::new();
        self.own_types(ty, &mut held);
        held.iter().all(|name| {
            let mut seen = Vec::new();
            let kinds = ["record", "choice"].iter();
            let mut own = kinds.flat_map(|kind| self.syntax.named(kind, last(name)));
            own.next().is_none() && !self.dropping.contains(&last(name))
                || self.has_no_lifetime(last(name), &mut seen)
                    && seen.iter().all(|name| self.shares_nothing(name))
        })
    }

    fn shares_nothing(&self, name: &str) -> bool {
        let kinds = ["record", "choice"].iter();
        let mut found = kinds.flat_map(|kind| self.syntax.named(kind, name));
        found.all(|own| {
            let text = self.syntax.text(own);
            let given = own.child_by_field_name("type_parameters");
            let given = given.map_or_default(Syntax::children);
            let generic = given.iter().any(|held| held.kind() != "const_parameter");
            let mut words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
            !generic
                && !text.contains('&')
                && !words.any(|word| SHARED.contains(&word) || word.starts_with("Atomic"))
        })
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
            if let Some((_, ty)) = held.filter(|(_, ty)| self.drops(ty))
                && !body.is_some_and(|body| self.gives_at_end(body, name))
            {
                self.runs_drop(child, ty, function.id());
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
