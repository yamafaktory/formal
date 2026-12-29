//! An answer that lends the caller a place, such as `&mut self.v`. Nothing runs after it, so the
//! model gives the value of the place at that time.

use tree_sitter::Node;

use super::{
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

const LENDING: [(&str, &str); 5] = [
    ("get_mut", "get"),
    ("first_mut", "first"),
    ("last_mut", "last"),
    ("as_mut", "as_ref"),
    ("as_deref_mut", "as_deref"),
];

const WHOLE: [&str; 2] = ["iter_mut", "as_mut_slice"];

const FOLLOWING: [&str; 15] = [
    "get_mut",
    "first_mut",
    "last_mut",
    "as_mut",
    "as_deref_mut",
    "unwrap",
    "expect",
    "ok_or",
    "ok_or_else",
    "find",
    "next",
    "nth",
    "last",
    "rev",
    "skip",
];

const HOLDING: [&str; 4] = ["Option", "Result", "Some", "Ok"];

impl<'t> Translator<'_, 't> {
    /// The type `T` of an answer `&mut T`.
    pub(super) fn lent_answer(&mut self, node: Node<'t>) -> Option<Outcome<Type>> {
        if Self::is_mutable(node) && node.parent().is_some_and(Self::is_field) {
            let held = node.child_by_field_name("type")?;
            return Some(self.ty(held));
        }
        let above = self.lent_by(node)?;
        let held = node.child_by_field_name("type")?;
        self.keeps |= self.calling.as_slice() == [above.id()];
        Some(self.ty(held))
    }

    /// The function that answers with `&mut T`, when `node` is that type.
    fn lent_by(&self, node: Node<'t>) -> Option<Node<'t>> {
        if !Self::is_mutable(node) {
            return None;
        }
        let mut below = node;
        loop {
            let above = below.parent()?;
            match above.kind() {
                "function_item" => {
                    let result = above.child_by_field_name("return_type");
                    return (result == Some(below)).then_some(above);
                }
                "tuple_type" | "type_arguments" => {}
                "generic_type" => {
                    let name = above.child_by_field_name("type")?;
                    if !HOLDING.contains(&self.syntax.text(name)) {
                        return None;
                    }
                }
                _ => return None,
            }
            below = above;
        }
    }

    fn is_mutable(node: Node<'t>) -> bool {
        node.kind() == "reference_type" && Self::is_mutable_reference(node)
    }

    fn is_field(node: Node<'t>) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        matches!(
            node.kind(),
            "field_declaration" | "ordered_field_declaration_list"
        ) && around.any(|held| held.kind() == "struct_item")
    }

    /// The fields of a struct that refer to a value the code can change.
    pub(super) fn lent_fields(&self, node: Node<'t>) -> Vec<String> {
        let Some(body) = node.child_by_field_name("body") else {
            return Vec::new();
        };
        let mut cursor = body.walk();
        let ordered = body.kind() == "ordered_field_declaration_list";
        let items = body.children_by_field_name("type", &mut cursor);
        if ordered {
            let lent = items
                .enumerate()
                .filter(|(_, item)| Self::is_mutable(*item));
            return lent.map(|(at, _)| format!("x{at}")).collect();
        }
        let mut names = Vec::new();
        for item in Syntax::children(body) {
            let part = |name: &str| item.child_by_field_name(name);
            if let (Some(name), Some(ty)) = (part("name"), part("type"))
                && Self::is_mutable(ty)
            {
                names.push(self.syntax.text(name).to_string());
            }
        }
        names
    }

    pub(super) fn is_lent_field(&self, ty: &Type, name: &str) -> bool {
        match self.types.head(ty) {
            Type::Shape(shape) => shape.lends.iter().any(|held| held == name),
            _ => false,
        }
    }

    /// Whether `node` is a field that refers to a value the code can change.
    pub(super) fn reads_lent_field(&mut self, node: Node<'t>) -> Outcome<bool> {
        let node = self.syntax.plain(node);
        let part = |name: &str| node.child_by_field_name(name);
        let (Some(from), Some(name)) = (part("value"), part("field")) else {
            return Ok(false);
        };
        if node.kind() != "field_expression" {
            return Ok(false);
        }
        let name = self.syntax.text(name);
        let at = name.starts_with(|letter: char| letter.is_ascii_digit());
        let name = if at {
            format!("x{name}")
        } else {
            name.to_string()
        };
        let saved = self.clone();
        let from = self.value(from);
        let lent = from.map(|from| self.is_lent_field(&from.ty, &name));
        self.back_to(saved);
        lent
    }

    /// The names in `node` whose value refers to one that the code can change through them.
    pub(super) fn referring(&self, node: Node<'t>, function: Node<'t>) -> Vec<&'t str> {
        let parameters = function.child_by_field_name("parameters");
        let mut shared = Vec::new();
        for held in parameters.map_or_else(Vec::new, Syntax::children) {
            let ty = held.child_by_field_name("type").unwrap_or(held);
            let text = self.syntax.text(ty);
            if text.starts_with('&') && !Self::is_mutable_reference(ty) {
                let name = held.child_by_field_name("pattern");
                shared.push(name.map_or("self", |name| self.syntax.text(name)));
            }
        }
        let text = self.syntax.text(node);
        let words: Vec<&str> = text
            .split(|letter: char| !letter.is_alphanumeric() && letter != '_')
            .collect();
        let scope = self.frame.scope.iter();
        scope
            .filter(|held| words.contains(&held.name) && !shared.contains(&held.name))
            .filter(|held| self.refers(&held.ty))
            .map(|held| held.name)
            .collect()
    }

    pub(super) fn alone(&self, node: Node<'t>, value: &Value, name: &str) -> Outcome<()> {
        let lent = node.kind() == "field_expression" && self.is_lent_field(&value.ty, name);
        if lent && !self.stays_alone(node) {
            return Err(refusal(
                node,
                "another name can hold the reference that this field holds",
            ));
        }
        Ok(())
    }

    /// Whether no other name can hold the reference that `node` reads.
    fn stays_alone(&self, node: Node<'t>) -> bool {
        let Some(above) = node.parent() else {
            return false;
        };
        let part = |name: &str| above.child_by_field_name(name);
        match above.kind() {
            "field_expression" | "index_expression" | "unary_expression" | "binary_expression" => {
                true
            }
            "parenthesized_expression" => self.stays_alone(above),
            "reference_expression" => !Self::is_mutable_reference(above),
            "assignment_expression" | "compound_assignment_expr" => part("left") == Some(node),
            "arguments" => self.is_borrowed(node, above) || self.is_placed(node),
            _ => self.is_placed(node),
        }
    }

    pub(super) fn is_mutable_reference(node: Node<'t>) -> bool {
        let mut cursor = node.walk();
        let mut children = node.children(&mut cursor);
        children.any(|child| child.kind() == "mutable_specifier")
    }

    /// Whether each function that the call can mean takes this argument by reference.
    fn is_borrowed(&self, argument: Node<'t>, arguments: Node<'t>) -> bool {
        let called = arguments
            .parent()
            .and_then(|call| call.child_by_field_name("function"));
        let Some(called) = called else {
            return false;
        };
        let of_value = called.kind() == "field_expression";
        let text = self.syntax.text(called);
        let name = text.rsplit(['.', ':']).next().unwrap_or(text).trim();
        let at = Syntax::children(arguments)
            .iter()
            .position(|held| *held == argument);
        let functions = self.syntax.named("function", name);
        if functions.is_empty() && ["take", "replace", "swap"].contains(&name) {
            return text.contains("mem::");
        }
        let Some(at) = at.filter(|_| !functions.is_empty()) else {
            return false;
        };
        functions.into_iter().all(|function| {
            let list = function.child_by_field_name("parameters");
            let mut list = list.map_or_else(Vec::new, Syntax::children);
            if of_value {
                list.retain(|held| held.kind() != "self_parameter");
            }
            let ty = list
                .get(at)
                .and_then(|held| held.child_by_field_name("type"));
            ty.is_some_and(|ty| ty.kind() == "reference_type")
        })
    }

    /// Whether the code puts another reference at `node`, or can do so later.
    pub(super) fn is_replaced(node: Node<'t>) -> bool {
        let mut below = node;
        while let Some(above) = below.parent() {
            match above.kind() {
                "parenthesized_expression" => below = above,
                "assignment_expression" => {
                    return above.child_by_field_name("left") == Some(below);
                }
                "reference_expression" => return Self::is_mutable_reference(above),
                _ => return false,
            }
        }
        false
    }

    /// Whether a value of `ty` holds a reference to a value that the code can change.
    pub(super) fn refers(&self, ty: &Type) -> bool {
        self.types.resolved(ty).refers()
    }

    /// Refuses a new value that refers to another one, unless it goes out to the caller at once.
    pub(super) fn hands_over(&self, node: Node<'t>, ty: &Type) -> Outcome<()> {
        if self.refers(ty) && !self.is_placed(node) {
            return Err(refusal(
                node,
                "a value made here refers to another one that the code can change",
            ));
        }
        Ok(())
    }

    /// Whether the answer of `function` can refer to a value that the code can change.
    pub(super) fn lends_answer(&self, function: Node<'t>) -> bool {
        let result = function.child_by_field_name("return_type");
        result.is_some_and(|result| self.has_lent(result, function, &mut Vec::new()))
    }

    fn has_lent(&self, node: Node<'t>, function: Node<'t>, seen: &mut Vec<&'t str>) -> bool {
        if self.lent_by(node).is_some() {
            return true;
        }
        let mut name = self.syntax.text(node);
        if node.kind() == "type_identifier" {
            if name == "Self"
                && let Some(owner) = self.owner(function)
            {
                let owner = self.syntax.text(owner);
                name = owner.split('<').next().unwrap_or(owner).trim();
            }
            if seen.contains(&name) {
                return false;
            }
            seen.push(name);
            let kinds = ["record", "choice"];
            let mut found = kinds.iter().flat_map(|kind| self.syntax.named(kind, name));
            return found.any(|held| {
                held.child_by_field_name("body").is_some_and(|body| {
                    !self.lent_fields(held).is_empty() || self.has_lent(body, function, seen)
                })
            });
        }
        let mut cursor = node.walk();
        let mut children = node.named_children(&mut cursor);
        children.any(|child| self.has_lent(child, function, seen))
    }

    /// Whether `node` is in a function that lends its answer.
    pub(super) fn is_lending(&self, node: Node<'t>) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        function.is_some_and(|function| self.lends_answer(function))
    }

    /// Whether the function answers with this place, or with a part of it, and does nothing after.
    pub(super) fn is_placed(&self, node: Node<'t>) -> bool {
        self.is_lending(node) && self.goes_out(node)
    }

    fn goes_out(&self, node: Node<'t>) -> bool {
        let mut held = node;
        loop {
            if self.is_last(held) {
                return true;
            }
            let Some(above) = held.parent() else {
                return false;
            };
            let field = |node: Node<'t>, name: &str| node.child_by_field_name(name);
            let follows = match above.kind() {
                "tuple_expression"
                | "arguments"
                | "try_expression"
                | "parenthesized_expression"
                | "field_initializer"
                | "field_initializer_list"
                | "struct_expression" => true,
                "field_expression" => {
                    let call = above.parent();
                    let name = field(above, "field").map(|name| self.syntax.text(name));
                    call.and_then(|call| field(call, "function")) == Some(above)
                        && name.is_some_and(|name| FOLLOWING.contains(&name))
                }
                "call_expression" => {
                    let called = field(above, "function");
                    called == Some(held) || called.is_some_and(|name| self.is_made_by(name))
                }
                _ => false,
            };
            if !follows {
                return false;
            }
            held = above;
        }
    }

    fn is_made_by(&self, name: Node<'t>) -> bool {
        let name = self.syntax.text(name);
        let own = self.syntax.named("record", name);
        HOLDING.contains(&name) || name == "Self" || !own.is_empty()
    }

    pub(super) fn placed(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let value = form.part("value").ok_or_else(|| self.unknown(node))?;
        if self.is_placed(node) {
            return self.value(value);
        }
        let place = self.place(value)?;
        if !place.is_apart() {
            return Err(self.unknown(node));
        }
        self.changeable(node, place.name)?;
        self.outer_owner(node, &place.value)?;
        Ok(place.value)
    }

    /// The method that reads what `name` lends, when the call lends its answer to the caller.
    pub(super) fn reading(&mut self, node: Node<'t>, form: &Form<'t>, name: &'t str) -> &'t str {
        let read = LENDING.iter().find(|(lending, _)| *lending == name);
        let (Some((_, read)), Some(receiver)) = (read, form.part("receiver")) else {
            return name;
        };
        if !self.is_placed(node) || !self.is_of_library(receiver) {
            return name;
        }
        read
    }

    /// The list itself, when a call lends all of it to the caller.
    pub(super) fn lent_whole(&mut self, node: Node<'t>, form: &Form<'t>) -> Option<Node<'t>> {
        let name = self.syntax.text(form.part("name")?);
        let receiver = form.part("receiver")?;
        let whole = WHOLE.contains(&name) && self.is_placed(node) && self.is_of_library(receiver);
        whole.then_some(receiver)
    }

    fn is_of_library(&mut self, receiver: Node<'t>) -> bool {
        let saved = self.clone();
        let ty = self.value(receiver).map(|value| self.types.head(&value.ty));
        self.back_to(saved);
        matches!(
            ty,
            Ok(Type::List(_) | Type::Array(..) | Type::Map(..) | Type::Option(_))
        )
    }
}
