//! The functions that take a value out of its place, and the default value of a type.

use tree_sitter::Node;

use super::{
    lean::escaped,
    outside::WITH,
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
        unit,
    },
    types::{
        Type,
        width_of,
    },
};

const CLONING: [&str; 18] = [
    "clone_from",
    "clone_from_slice",
    "clone_into",
    "cloned",
    "concat",
    "cycle",
    "extend_from_slice",
    "fill",
    "from",
    "into",
    "into_owned",
    "make_mut",
    "repeat",
    "resize",
    "to_owned",
    "to_vec",
    "unwrap_or_clone",
    "vec",
];
const POINTING: [&str; 3] = ["*", "as_deref", "as_deref_mut"];
pub(super) const NO_DEFAULT: &str = "formal does not know the default value of this type";
const MEMORY: [&str; 3] = ["mem", "std::mem", "core::mem"];

impl<'t> Translator<'_, 't> {
    pub(super) fn of_memory(
        &mut self,
        node: Node<'t>,
        ty: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let from = self.syntax.text(ty);
        if !self.checked() || !MEMORY.contains(&from) || self.declares(from) {
            return Ok(None);
        }
        let mut arguments = arguments.to_vec();
        let lent = self.lent_arguments(node, &mut arguments)?;
        let known = match name {
            "take" => arguments.len() == 1,
            "replace" | "swap" => arguments.len() == 2,
            _ => false,
        };
        if !known || lent.len() != arguments.len() - usize::from(name == "replace") {
            return Err(self.unknown(node));
        }
        let first = arguments[0];
        let new = if let Some(second) = arguments.get(1) {
            let value = self.read(*second)?;
            self.fixed(&value)
        } else {
            let held = self.read(first)?;
            self.default_now(node, &held.ty)?
        };
        let old = self.read(first)?;
        let old = self.fixed(&old);
        self.put(node, first, &new)?;
        if self.is_plain(&old.ty) {
            self.plain.borrow_mut().insert(node.id());
        }
        if name == "swap" {
            self.put(node, arguments[1], &old)?;
            return Ok(Some(unit()));
        }
        Ok(Some(old))
    }

    /// The arguments that a call gets as a place it can change, without the `&mut` in front.
    pub(super) fn lent_arguments(
        &mut self,
        node: Node<'t>,
        arguments: &mut [Node<'t>],
    ) -> Outcome<Vec<Node<'t>>> {
        let mut lent = self.inner_arguments(node, arguments)?;
        for argument in arguments.iter() {
            let name = self
                .root(*argument)
                .filter(|name| self.syntax.text(*argument) == *name);
            let own = name.is_some_and(|name| {
                let held = self
                    .find(name)
                    .is_some_and(|held| held.text == escaped(name));
                held && self.frame.lent.contains(&name) || self.is_pointer(name)
            });
            if !lent.contains(argument) && (own || self.reads_lent_field(*argument)?) {
                lent.push(*argument);
            }
        }
        Ok(lent)
    }

    pub(super) fn exact(&mut self, node: Node<'t>) -> Option<u64> {
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node)?;
        match form.kind {
            "number" => {
                let value = self.number(node).ok()?;
                self.same(node, &value.ty, &Type::Int("usize")).ok()?;
                value.text.parse().ok()
            }
            "binary" => {
                let left = self.exact(form.part("left")?)?;
                let right = self.exact(form.part("right")?)?;
                match self.syntax.text(form.part("operator")?) {
                    "+" => left.checked_add(right),
                    "-" => left.checked_sub(right),
                    "*" => left.checked_mul(right),
                    "/" => left.checked_div(right),
                    "%" => left.checked_rem(right),
                    _ => None,
                }
            }
            "size_of" => self.size_of(node, form).ok()?.text.parse().ok(),
            "name" => self.exact_constant(node),
            _ => None,
        }
    }

    fn exact_constant(&mut self, node: Node<'t>) -> Option<u64> {
        let name = self.syntax.text(node);
        if self.find(name).is_some() || self.frame.locals.contains(&name) {
            return None;
        }
        let found = self.look(&["constant"], name);
        let [constant] = found.as_slice() else {
            return None;
        };
        if self.syntax.altered(name, *constant).is_some() || self.open.iter().any(|own| own == name)
        {
            return None;
        }
        let form = self.syntax.form(*constant)?;
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(*constant));
        self.open.push(name.to_string());
        let size = form.part("type").and_then(|ty| self.ty(ty).ok());
        let size = size.filter(|ty| matches!(ty, Type::Int("usize")));
        let size = size.and_then(|_| self.exact(form.part("value")?));
        self.open.pop();
        self.from = from;
        size
    }

    fn bytes_of(&mut self, node: Node<'t>) -> Option<u32> {
        let mut node = node;
        for _ in 0..8 {
            let name = self.syntax.text(node);
            let generic = self.generics.iter().any(|(held, _)| *held == name);
            if generic || self.syntax.foreign(&self.from, name) {
                return None;
            }
            let found = self.look(&["record", "choice", "alias", "unlike", "shortened"], name);
            let own = match found.as_slice() {
                [] => {
                    return match name {
                        "bool" => Some(1),
                        "char" => Some(4),
                        _ => width_of(name).map(|width| width.bits / 8),
                    };
                }
                [own] => *own,
                _ => return None,
            };
            if self.syntax.altered(name, own).is_some() {
                return None;
            }
            let form = self.syntax.form(own).filter(|form| form.kind == "alias")?;
            node = form.part("type")?;
            self.from = self.syntax.module_of(own);
        }
        None
    }

    pub(super) fn size_of(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let name = form.part("name").map_or("", |name| self.syntax.text(name));
        let own = name.split("::").next().unwrap_or(name);
        if self.declares(own)
            || !self.functions(own).is_empty()
            || self.syntax.is_own_module(&self.from, own)
        {
            return Err(self.unknown(node));
        }
        let from = self.from.clone();
        let size = form.part("type").and_then(|ty| self.bytes_of(ty));
        self.from = from;
        let Some(size) = size else {
            let ty = form.part("type").filter(|_| self.reach.open);
            let ty = self.syntax.text(ty.ok_or_else(|| self.unknown(node))?);
            let whole = format!("size_of::<{}>", self.whole_path(ty));
            let whole = if self.generics.is_empty() {
                whole
            } else {
                self.here(node, &whole)
            };
            return self.asked(node, whole, &[], Some(Type::Int("usize")), false);
        };
        Ok(Value {
            text: size.to_string(),
            ty: Type::Int("usize"),
        })
    }

    pub(super) fn no_own_meaning(&self) -> Outcome<()> {
        for (ty, name, word) in self.unlike.iter() {
            let hidden = match word.as_str() {
                "clone" => CLONING.as_slice(),
                "deref" | "deref_mut" => POINTING.as_slice(),
                _ => &[],
            };
            let is = |text: &str| text == word || hidden.contains(&text);
            if self
                .bodies
                .iter()
                .any(|body| self.has_word(*body, name, &is))
            {
                if self.reach.open {
                    let mut handles = self.reach.handles.borrow_mut();
                    handles.insert(ty.id(), format!("a function `{word}` of its own"));
                    let copies = self.syntax.own_copies.get() || word == "clone";
                    self.syntax.own_copies.set(copies);
                }
                return Err(refusal(
                    *ty,
                    &format!("`{name}` has a function `{word}` of its own"),
                ));
            }
        }
        Ok(())
    }

    /// Refuses to copy a value of `ty` when the code decides itself what a copy of it is.
    pub(super) fn copied(&self, node: Node<'t>, ty: &Type) -> Outcome<()> {
        let own = format!("{WITH}a function `clone` of its own");
        let mut own = self
            .outer_types
            .iter()
            .filter(|(_, whole)| whole.ends_with(&own));
        let mut held = Vec::new();
        let mut open = Vec::new();
        self.types.unknowns(ty, &mut open);
        let unread = !open.is_empty() && self.syntax.own_copies.get();
        self.types
            .settled(ty, self.integer)
            .unwrap_or_else(|| ty.clone())
            .outside(&mut held);
        if unread || own.any(|(name, _)| held.contains(name)) {
            return Err(refusal(
                node,
                "the code decides itself what a copy of this value is",
            ));
        }
        Ok(())
    }

    pub(super) fn is_cloning(name: &str) -> bool {
        CLONING.contains(&name)
    }

    /// Whether the `*` at `node` can reach a value of the type `name`.
    fn may_read(&self, node: Node<'t>, name: &str) -> bool {
        let read = self.stars.get(&node.id());
        read.is_none_or(|types| {
            types.iter().any(|ty| {
                let head = self.types.head(ty);
                matches!(head, Type::Open(_))
                    || self.types.name(&head).is_some_and(|held| held == name)
            })
        })
    }

    fn has_word(&self, node: Node<'t>, name: &str, is: &impl Fn(&str) -> bool) -> bool {
        let first = node.child(0);
        let form = self.syntax.form(node);
        let filled = form.is_some_and(|form| form.kind == "list" && form.part("times").is_some());
        let star = first.is_some_and(|sign| sign.kind() == "*") && is("*");
        if (star && self.may_read(node, name)) || (filled && is("vec")) {
            return true;
        }
        let mut cursor = node.walk();
        let mut children = node.children(&mut cursor);
        if node.child_count() == 0 {
            return node.is_named() && is(self.syntax.text(node));
        }
        children.any(|child| self.has_word(child, name, is))
    }

    pub(super) fn put(&mut self, node: Node<'t>, at: Node<'t>, value: &Value) -> Outcome<()> {
        self.reads_twice(at)?;
        let place = self.place(at)?;
        self.changeable(node, place.name)?;
        self.same(node, &value.ty, &place.value.ty)?;
        self.replaces(node, &value.ty);
        let root = self.variable(node, place.name)?.text;
        self.store_in(&place, &root, &value.text);
        Ok(())
    }

    pub(super) fn blank(&mut self, node: Node<'t>, ty: &Type) -> Outcome<Value> {
        let text = match self.blank_text(ty) {
            Some(text) => text,
            None if self.types.settled(ty, self.integer).is_none() => {
                self.needing.insert(self.marked.len(), node.id());
                self.marked.push(ty.clone());
                format!("⧼{}⧽", self.marked.len() - 1)
            }
            None => return Err(refusal(node, NO_DEFAULT)),
        };
        Ok(Value {
            text: format!("({text} : {})", self.lean_type(ty)),
            ty: ty.clone(),
        })
    }

    pub(super) fn or_blank(
        &mut self,
        node: Node<'t>,
        held: Value,
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        let held = self.library(node, "option.map", &[held, unit()], arguments)?;
        let held = held.ok_or_else(|| self.unknown(node))?;
        let item = self.types.open();
        self.same(node, &held.ty, &Type::Option(Box::new(item.clone())))?;
        let blank = self.blank(node, &item)?;
        Ok(Value {
            text: format!("(Option.getD {} {})", held.text, blank.text),
            ty: item,
        })
    }

    pub(super) fn blank_text(&self, ty: &Type) -> Option<String> {
        Some(match self.types.head(ty) {
            Type::Int(_) => "0".to_string(),
            Type::Bool => "false".to_string(),
            Type::List(item) if let Some(size) = self.types.size(ty) => {
                format!("(List.replicate {size} {})", self.blank_text(&item)?)
            }
            Type::List(_) | Type::Text(_) | Type::Set(..) | Type::Map(..) => "[]".to_string(),
            Type::Option(_) => "none".to_string(),
            Type::Tuple(parts) => {
                let parts: Option<Vec<String>> =
                    parts.iter().map(|part| self.blank_text(part)).collect();
                format!("({})", parts?.join(", "))
            }
            Type::Shape(shape) if shape.record && shape.hidden.is_empty() => {
                if !self.derives_default(&shape.name)
                    || !self.owned(Some(&shape.name), "default").is_empty()
                {
                    return None;
                }
                let fields: Option<Vec<String>> = shape
                    .fields()
                    .iter()
                    .map(|(_, ty)| self.blank_text(ty))
                    .collect();
                format!("⟨{}⟩", fields?.join(", "))
            }
            _ => return None,
        })
    }

    /// The default value of `ty`, through the functions that the code writes for it.
    fn default_now(&mut self, node: Node<'t>, ty: &Type) -> Outcome<Value> {
        if self.blank_text(ty).is_some() {
            return self.blank(node, ty);
        }
        let head = self.types.head(ty);
        let learnt = self.reach.defaults.borrow().contains(&node.id());
        if self.reach.open && (matches!(head, Type::Outside(_)) || learnt) {
            let owner = self.types.name(ty);
            let whole = format!("{}::default", owner.as_deref().unwrap_or("Default"));
            return self.asked(node, whole, &[], Some(ty.clone()), true);
        }
        match head {
            Type::Tuple(parts) => {
                let mut texts = Vec::new();
                for part in &parts {
                    texts.push(self.default_now(node, part)?.text);
                }
                return Ok(Value {
                    text: format!("({})", texts.join(", ")),
                    ty: ty.clone(),
                });
            }
            Type::Shape(shape) if shape.hidden.is_empty() => {
                let own = self.owned(Some(&shape.name), "default");
                if let [function] = own.as_slice()
                    && self.trait_of(*function).as_deref() == Some("Default")
                {
                    let done = self.copied_for(node, "default", *function, &[], Vec::new())?;
                    let value = self.run(node, &done, &[], Vec::new(), &[], 0)?;
                    self.same(node, &value.ty, ty)?;
                    return Ok(value);
                }
                let settled = self.types.settled(ty, self.integer).is_some();
                let derived = own.is_empty() && self.derives_default(&shape.name);
                if settled && derived && shape.record {
                    let mut texts = Vec::new();
                    for (_, ty) in shape.fields() {
                        texts.push(match self.blank_text(ty) {
                            Some(text) => text,
                            None => self.default_now(node, ty)?.text,
                        });
                    }
                    return Ok(Value {
                        text: format!("(⟨{}⟩ : {})", texts.join(", "), self.lean_type(ty)),
                        ty: ty.clone(),
                    });
                }
            }
            _ => {}
        }
        self.blank(node, ty)
    }

    fn derives_default(&self, name: &str) -> bool {
        let [own] = self.syntax.named("record", name)[..] else {
            return false;
        };
        self.syntax.beside(own).any(|held| {
            let text = self.syntax.text(held);
            let mut words = text.split(|letter: char| !letter.is_alphanumeric());
            words.any(|word| word == "derive") && words.any(|word| word == "Default")
        })
    }

    pub(super) fn default_value(
        &mut self,
        node: Node<'t>,
        ty: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let from = self.syntax.text(ty);
        if !self.checked() || name != "default" || !arguments.is_empty() {
            return Ok(None);
        }
        if from == "Default" {
            if self.declares(from) {
                return Ok(None);
            }
            let aim = self.aim_at(node, true)?;
            let ty = aim.unwrap_or_else(|| self.types.open());
            return self.default_now(node, &ty).map(Some);
        }
        let held = self.generics.iter().find(|(name, _)| *name == from);
        let held = held.map(|(_, ty)| ty.clone());
        let owner = held.or_else(|| self.named_type(ty).ok());
        let Some(owner) = owner else {
            return Ok(None);
        };
        let own = self.types.name(&owner);
        if !self.owned(own.as_deref(), name).is_empty() {
            return Ok(None);
        }
        self.default_now(node, &owner).map(Some)
    }
}
