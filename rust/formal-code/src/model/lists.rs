//! Which lists a function may change without another name seeing it.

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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Change {
    Longer,
    Items,
}

#[derive(Clone, Copy)]
pub(super) struct Owed<'t> {
    pub(super) node: Node<'t>,
    pub(super) name: &'t str,
    pub(super) change: Change,
}

const SHARED: &str = "another name can hold the list that this line changes";

impl<'t> Translator<'_, 't> {
    fn slices(&self) -> bool {
        self.language.setting("lists") == Some("slices")
    }

    pub(super) fn owes(&mut self, node: Node<'t>, name: &'t str, change: Change) {
        if self.language.setting("lists").is_some() {
            self.frame.owed.push(Owed { node, name, change });
        }
    }

    pub(super) fn settle_lists(
        &self,
        body: Node<'t>,
        parameters: &[(&'t str, Type)],
    ) -> Outcome<Vec<usize>> {
        let mut longer = Vec::new();
        for owed in &self.frame.owed {
            let at = parameters.iter().position(|(name, _)| *name == owed.name);
            let alone = |at: usize| {
                let mut others = parameters.iter().enumerate();
                !others.any(|(other, (_, ty))| other != at && self.has_list(ty))
            };
            let allowed = match at {
                Some(at) => self.slices() && owed.change == Change::Longer && alone(at),
                None => true,
            };
            let made = self.made_here(body, owed.name, at.is_some());
            let kept = owed.change == Change::Longer && self.slices()
                || !self.escapes(body, owed.name, None, false);
            if !(allowed && made && kept && self.still(body, *owed)) {
                return Err(refusal(owed.node, SHARED));
            }
            longer.extend(at);
        }
        Ok(longer)
    }

    fn has_list(&self, ty: &Type) -> bool {
        match self.types.head(ty) {
            Type::List(_) | Type::Open(_) => true,
            Type::Option(inner) => self.has_list(&inner),
            Type::Result(good, bad) => self.has_list(&good) || self.has_list(&bad),
            Type::Tuple(parts) => parts.iter().any(|part| self.has_list(part)),
            Type::Shape(shape) => shape
                .variants
                .iter()
                .flat_map(|variant| &variant.fields)
                .any(|(_, ty)| self.has_list(ty)),
            _ => false,
        }
    }

    fn made_here(&self, body: Node<'t>, name: &str, parameter: bool) -> bool {
        let mut found = parameter || self.frame.results.contains(&name);
        let mut made = true;
        self.syntax.within(body, &mut |form| {
            let mut names = self.assigned(form);
            for part in ["name", "index", "pattern"] {
                if matches!(form.kind, "let" | "each" | "bind" | "as") {
                    let held = form.part(part);
                    if let Some(held) = held {
                        self.leaves(held, &mut names);
                    }
                }
            }
            if !names.contains(&name) || form.kind == "update" || form.part("place").is_some() {
                return;
            }
            found = true;
            let plain = matches!(form.kind, "let" | "assign") && form.part("pattern").is_none();
            made &= plain
                && form.part("value").is_none_or(|value| {
                    self.longer(value, name) || !parameter && self.is_new(value)
                });
        });
        found && made
    }

    fn longer(&self, node: Node<'t>, name: &str) -> bool {
        let node = self.syntax.plain(node);
        let Some(form) = self.syntax.form(node) else {
            return false;
        };
        let list = match form.kind {
            "extend" => form.part("list"),
            "call" => {
                let found = self.extending.iter().find(|(call, _)| *call == node.id());
                found.map(|(_, list)| *list)
            }
            _ => None,
        };
        list.is_some_and(|list| {
            let list = self.syntax.plain(list);
            self.is_name(list, name) || self.longer(list, name)
        })
    }

    fn is_name(&self, node: Node<'t>, name: &str) -> bool {
        let form = self.syntax.form(node);
        form.is_some_and(|form| form.kind == "name") && self.syntax.text(node) == name
    }

    fn is_new(&self, node: Node<'t>) -> bool {
        let node = self.syntax.plain(node);
        let Some(form) = self.syntax.form(node) else {
            return false;
        };
        match form.kind {
            "list" | "filled" => true,
            "none" => self.pointers(),
            "make" | "cast" => self.new.contains(&node.id()),
            "slice" | "binary" => !self.slices(),
            "extend" => form.part("list").is_some_and(|list| self.is_new(list)),
            _ => false,
        }
    }

    fn escapes(
        &self,
        node: Node<'t>,
        name: &str,
        above: Option<(Node<'t>, &Form<'t>)>,
        last: bool,
    ) -> bool {
        let plain = self.syntax.plain(node);
        if self.is_name(plain, name) {
            return !last && !above.is_some_and(|(at, form)| self.only_reads(at, form, plain));
        }
        let form = self.syntax.form(plain);
        let last = match form.map(|form| form.kind) {
            Some("return") => true,
            Some(kind) => last && kind == "tuple",
            None => last,
        };
        let children = match form {
            Some(form) if matches!(form.kind, "let" | "assign" | "update" | "writes") => {
                form.all("value").chain(form.all("place")).collect()
            }
            _ => Syntax::children(plain),
        };
        let above = form.map(|form| (plain, form)).or(above);
        children
            .into_iter()
            .any(|child| self.escapes(child, name, above, last))
    }

    fn only_reads(&self, at: Node<'t>, form: &Form<'t>, node: Node<'t>) -> bool {
        let is = |part: &str| form.all(part).any(|held| self.syntax.plain(held) == node);
        let copies = !self.slices();
        match form.kind {
            "item" | "length" | "each" => is("value"),
            "extend" => is("list") || is("all"),
            "slice" => copies && is("value"),
            "binary" => copies,
            "cast" => self.new.contains(&at.id()),
            "update" => is("place") || copies && form.setting("operator") != Some("append"),
            _ => false,
        }
    }

    fn returned(&self, node: Node<'t>) -> bool {
        let mut above = node.parent();
        while let Some(node) = above {
            match self.syntax.form(node).map(|form| form.kind) {
                Some("group") | None => above = node.parent(),
                Some(kind) => return kind == "return",
            }
        }
        false
    }

    fn still(&self, body: Node<'t>, owed: Owed<'t>) -> bool {
        let mut still = true;
        self.syntax.within(body, &mut |form| {
            let (Some(value), Some(inner)) = (form.part("value"), form.part("body")) else {
                return;
            };
            let live = !self.slices()
                || owed.change == Change::Items && form.setting("over") != Some("index");
            let inside = inner.start_byte() <= owed.node.start_byte()
                && owed.node.end_byte() <= inner.end_byte();
            if form.kind == "each" && live && inside && self.reads(value, owed.name) {
                still = false;
            }
        });
        still
    }

    fn reads(&self, node: Node<'t>, name: &str) -> bool {
        self.is_name(node, name)
            || Syntax::children(node)
                .into_iter()
                .any(|child| self.reads(child, name))
    }

    pub(super) fn extendable(&mut self, node: Node<'t>, list: Node<'t>) -> Outcome<()> {
        let list = self.syntax.plain(list);
        if self.is_new(list) || self.longest(list) {
            return Ok(());
        }
        let name = self.syntax.text(list);
        let mut above = node;
        let mut alone = self.returned(node);
        while let Some(parent) = above.parent() {
            let Some(form) = self.syntax.form(parent) else {
                above = parent;
                continue;
            };
            match form.kind {
                "group" => above = parent,
                "extend" if form.part("list").is_some_and(|held| held == above) => above = parent,
                "tuple" => {
                    alone |= self.returned(parent);
                    break;
                }
                "assign" => {
                    alone |= form
                        .part("name")
                        .is_some_and(|held| self.syntax.text(held) == name);
                    break;
                }
                "return" => {
                    alone = true;
                    break;
                }
                _ => break,
            }
        }
        if !alone || !self.is_name(list, name) {
            return Err(refusal(node, SHARED));
        }
        self.owes(node, name, Change::Longer);
        Ok(())
    }

    fn longest(&self, list: Node<'t>) -> bool {
        let form = self.syntax.form(list);
        form.is_some_and(|form| form.kind == "extend")
            || self.extending.iter().any(|(call, _)| *call == list.id())
    }

    pub(super) fn extend(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let list = form.part("list").ok_or_else(|| self.unknown(node))?;
        let nodes: Vec<Node<'t>> = std::iter::once(list)
            .chain(form.all("item"))
            .chain(form.all("all"))
            .collect();
        let mut values = self.values(&nodes)?.into_iter();
        let mut whole = values.next().ok_or_else(|| self.unknown(node))?;
        self.extendable(node, list)?;
        let item = self.types.open();
        let ty = Type::List(Box::new(item.clone()));
        whole = self.coerced(whole, &ty);
        self.same(node, &whole.ty, &ty)?;
        let mut texts = Vec::new();
        for value in values {
            if form.part("all").is_some() {
                let head = self.types.head(&value.ty);
                let bytes = matches!(head, Type::Text(_));
                let wanted = if bytes { Type::Int("u8") } else { item.clone() };
                self.same(node, &wanted, &item)?;
                let value = self.coerced(value, &ty);
                if !bytes {
                    self.same(node, &value.ty, &ty)?;
                }
                return Ok(Value {
                    text: format!("({} ++ {})", whole.text, value.text),
                    ty: whole.ty,
                });
            }
            let value = self.coerced(value, &item);
            self.same(node, &value.ty, &item)?;
            texts.push(value.text);
        }
        Ok(Value {
            text: format!("({} ++ [{}])", whole.text, texts.join(", ")),
            ty: whole.ty,
        })
    }

    pub(super) fn filled(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let (Some(ty), Some(size)) = (form.part("type"), form.part("size")) else {
            return Err(self.unknown(node));
        };
        let ty = self.ty(ty)?;
        let Type::List(item) = self.types.head(&ty) else {
            return Err(self.unknown(node));
        };
        for size in [Some(size), form.part("room")].into_iter().flatten() {
            if !self.small(size) {
                return Err(refusal(
                    size,
                    "formal needs a size here that is a number or comes from a length",
                ));
            }
        }
        let size = self.value(size)?;
        self.integer(node, &size)?;
        let zero = item.zero().ok_or_else(|| self.unknown(node))?;
        let text = if size.text == "0" {
            "[]".to_string()
        } else {
            format!("(List.replicate (Int.toNat {}) {zero})", size.text)
        };
        Ok(Value { text, ty })
    }

    pub(super) fn settled_size(&self, node: Node<'t>) -> bool {
        let held = self.syntax.plain(node);
        let form = self.syntax.form(held);
        let fixed = form.is_some_and(|form| match form.kind {
            "number" => true,
            "name" => self.find(self.syntax.text(held)).is_none(),
            _ => false,
        });
        fixed || !self.checked() || self.small(node)
    }

    fn small(&self, node: Node<'t>) -> bool {
        let node = self.syntax.plain(node);
        let Some(form) = self.syntax.form(node) else {
            return false;
        };
        match form.kind {
            "number" => self.syntax.text(node).len() < 5,
            "length" => true,
            "binary" => {
                let sign = form.part("operator").map(|sign| self.syntax.text(sign));
                let parts = [form.part("left"), form.part("right")];
                matches!(sign, Some("+" | "*"))
                    && parts.into_iter().flatten().all(|part| self.small(part))
            }
            _ => false,
        }
    }
}
