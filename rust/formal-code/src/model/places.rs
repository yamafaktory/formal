//! A place inside a value that the code changes.

use tree_sitter::Node;

use super::{
    lean::escaped,
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

#[derive(Clone)]
pub(super) enum Step {
    Field(String),
    Item {
        at: String,
        held: String,
    },
    Entry {
        key: String,
        held: String,
    },
    Slice {
        from: String,
        to: String,
        held: String,
    },
    Held(String),
}

#[derive(Clone)]
pub(super) struct Place<'t> {
    pub(super) name: &'t str,
    pub(super) path: Vec<Step>,
    pub(super) value: Value,
}

impl Place<'_> {
    pub(super) fn with(&self, root: &str, value: &str) -> String {
        changed(root, &self.path, value)
    }

    pub(super) fn in_list(&self) -> bool {
        matches!(self.path.first(), Some(Step::Item { .. }))
    }
}

pub(super) fn changed(root: &str, path: &[Step], value: &str) -> String {
    let mut fields = Vec::new();
    for step in path {
        match step {
            Step::Field(name) => fields.push(name.as_str()),
            _ => break,
        }
    }
    let rest = &path[fields.len()..];
    let from = [&[root], fields.as_slice()].concat().join(".");
    let value = match rest.split_first() {
        Some((Step::Item { at, held }, rest)) => {
            let value = changed(held, rest, value);
            format!("(List.set {from} (Int.toNat {at}) {value})")
        }
        Some((Step::Entry { key, held }, rest)) => {
            let value = changed(held, rest, value);
            format!("(Lang.withEntry {from} {key} {value})")
        }
        Some((Step::Slice { from: at, held, .. }, rest)) => {
            let value = changed(held, rest, value);
            format!("(Lang.putBack {from} {at} {value})")
        }
        Some((Step::Held(held), rest)) => format!("(some {})", changed(held, rest, value)),
        _ => value.to_string(),
    };
    if fields.is_empty() {
        value
    } else {
        format!("{{ {root} with {} := {value} }}", fields.join("."))
    }
}

impl<'t> Translator<'_, 't> {
    pub(super) fn place(&mut self, node: Node<'t>) -> Outcome<Place<'t>> {
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        if form.kind == "name" {
            let name = self.syntax.text(node);
            return Ok(Place {
                name,
                path: Vec::new(),
                value: self.variable(node, name)?,
            });
        }
        if form.kind == "item" {
            return self.item_place(node, form);
        }
        if form.kind == "slice" && self.checked() {
            return self.slice_place(node, form);
        }
        if let Some(place) = self.reference_place(node)? {
            return Ok(place);
        }
        let at = form
            .part("at")
            .map(|at| format!("x{}", self.syntax.text(at)));
        let name = form
            .part("name")
            .map(|name| self.syntax.text(name).to_string())
            .or(at);
        let (Some(from), Some(name)) = (form.part("value"), name) else {
            return Err(self.unknown(node));
        };
        if !matches!(form.kind, "get" | "part") {
            return Err(self.unknown(node));
        }
        if self.language.setting("objects") == Some("shared") {
            return Err(refusal(
                node,
                "other names can hold the object that this line changes",
            ));
        }
        let mut place = self.place(from)?;
        if self.is_lent_field(&place.value.ty, &name) && Self::is_replaced(node) {
            return Err(self.unknown(node));
        }
        place.value = self.field(node, &place.value, &name)?;
        place.path.push(Step::Field(escaped(&name)));
        Ok(place)
    }

    fn item_place(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Place<'t>> {
        let (Some(from), Some(at)) = (form.part("value"), form.part("at")) else {
            return Err(self.unknown(node));
        };
        let mut place = self.place(from)?;
        if self.language.setting("lists").is_some() && !place.path.is_empty() {
            return Err(refusal(
                node,
                "another name can hold the list that this line changes",
            ));
        }
        let item = self.types.open();
        let list = Type::List(Box::new(item.clone()));
        self.same(node, &place.value.ty, &list)?;
        let at = self.value(at)?;
        self.integer(node, &at)?;
        let text = self.index(&place.value.text, &at.text);
        let at = self.unmoved(Value { text, ty: at.ty });
        let found = format!("(Lang.item {} {})", place.value.text, at.text);
        place.value = self.bind(&found, item);
        place.path.push(Step::Item {
            at: at.text,
            held: place.value.text.clone(),
        });
        Ok(place)
    }

    /// The place with each value on the way read again, for a loop that changes it in each turn.
    pub(super) fn renewed(&mut self, node: Node<'t>, mut place: Place<'t>) -> Outcome<Place<'t>> {
        let mut at_now = self.variable(node, place.name)?.text;
        for step in &mut place.path {
            match step {
                Step::Field(name) => at_now = format!("{at_now}.{name}"),
                Step::Item { at, held } => {
                    at_now = self
                        .bind(&format!("(Lang.item {at_now} {at})"), Type::Unit)
                        .text;
                    held.clone_from(&at_now);
                }
                Step::Slice { from, to, held } => {
                    let cut = format!("(Lang.cut {at_now} {from} {to})");
                    at_now = self.bind(&cut, Type::Unit).text;
                    held.clone_from(&at_now);
                }
                Step::Held(held) => {
                    at_now = format!("(Option.getD {at_now} default)");
                    held.clone_from(&at_now);
                }
                Step::Entry { .. } => return Err(self.unknown(node)),
            }
        }
        place.value.text = at_now;
        Ok(place)
    }
}
