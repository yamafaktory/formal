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
    types::{
        Type,
        projection,
    },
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
    /// The value `at` of a tuple of `count`.
    Part {
        at: usize,
        count: usize,
    },
    /// The value `at` of the `count` values that the case `case` of an enum holds.
    Case {
        owner: String,
        case: String,
        at: usize,
        count: usize,
    },
    /// The place that a function of the code gives. The text `puts` is a call that puts a value
    /// there, up to that value, and `after` ends the call and takes the changed value from it.
    Given {
        puts: String,
        after: String,
        held: String,
    },
    /// The field `field` of the outside value `from`, which the model read as `held`.
    Apart {
        from: String,
        field: String,
        held: Value,
    },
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

    pub(super) fn is_apart(&self) -> bool {
        let mut path = self.path.iter();
        path.any(|step| matches!(step, Step::Apart { .. }))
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
        Some((Step::Part { at, count }, rest)) => {
            let parts = replaced(&from, *at, *count, rest, value);
            format!("({})", parts.join(", "))
        }
        Some((
            Step::Case {
                owner,
                case,
                at,
                count,
            },
            rest,
        )) => {
            let held = format!("({owner}get{case} {from})");
            let parts = replaced(&held, *at, *count, rest, value);
            format!("({owner}{case} {})", parts.join(" "))
        }
        Some((Step::Given { puts, after, held }, rest)) => {
            format!("{puts}{}{after}", changed(held, rest, value))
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

fn replaced(whole: &str, at: usize, count: usize, rest: &[Step], value: &str) -> Vec<String> {
    let parts = (0..count).map(|part| {
        let own = projection(whole, part, count);
        if part == at {
            format!("({})", changed(&own, rest, value))
        } else {
            own
        }
    });
    parts.collect()
}

impl<'t> Translator<'_, 't> {
    pub(super) fn place(&mut self, node: Node<'t>) -> Outcome<Place<'t>> {
        let place = self.place_at(node)?;
        self.starred(node, &place.value.ty);
        Ok(place)
    }

    fn place_at(&mut self, node: Node<'t>) -> Outcome<Place<'t>> {
        let node = self.syntax.plain(node);
        if let Some(place) = self.given_at.get(&node.id()) {
            return Ok(place.clone());
        }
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
        if let Some((value, place)) = self.given_place(node)? {
            return Ok(Place { value, ..place });
        }
        if let Some(place) = self.reference_place(node)? {
            return Ok(place);
        }
        let at = form
            .part("at")
            .map(|at| format!("x{}", self.syntax.text(at)));
        let at_place = at.is_some();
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
        if let Type::Tuple(types) = self.types.head(&place.value.ty)
            && let Some(at) = name.strip_prefix('x').and_then(|at| at.parse().ok())
            && let Some(ty) = types.get(at)
        {
            place.value = Value {
                text: projection(&place.value.text, at, types.len()),
                ty: ty.clone(),
            };
            place.path.push(Step::Part {
                at,
                count: types.len(),
            });
            return Ok(place);
        }
        let called = node
            .parent()
            .and_then(|above| above.child_by_field_name("function"));
        if self.reach.open
            && called != Some(node)
            && let Some(owner) = self.outer_owner(node, &place.value)?
        {
            let from = place.value.text.clone();
            let field = name.trim_start_matches('x').to_string();
            let field = if at_place { field } else { name };
            let whole = format!("{owner}.{field}");
            let held = self.asked(node, whole, &[place.value], None, false)?;
            place.value = held.clone();
            place.path.push(Step::Apart { from, field, held });
            return Ok(place);
        }
        if !self.has_field(&place.value.ty, &name)
            && let Some(inner) =
                self.through_own(node, place.clone(), ["DerefMut", "deref_mut"], None)?
        {
            place = inner;
        }
        place.value = self.field(node, &place.value, &name)?;
        place.path.push(Step::Field(escaped(&name)));
        Ok(place)
    }

    fn has_field(&self, ty: &Type, name: &str) -> bool {
        match self.types.head(ty) {
            Type::Shape(shape) => {
                shape.hidden.iter().any(|held| held == name)
                    || shape.fields().iter().any(|(held, _)| held == name)
            }
            _ => false,
        }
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
        if self.reach.open && self.outer_owner(node, &place.value)?.is_some() {
            let at = self.value(at)?;
            let at = self.held(at);
            let from = format!("({}, {})", place.value.text, at.text);
            let held = self.outside_index(node, &place.value, &at, "index_mut")?;
            let held = held.ok_or_else(|| self.unknown(node))?;
            place.value = held.clone();
            let field = "index".to_string();
            place.path.push(Step::Apart { from, field, held });
            return Ok(place);
        }
        if matches!(self.types.head(&place.value.ty), Type::Shape(_)) {
            let by = self.value(at)?;
            let by = self.fixed(&by);
            let own = ["IndexMut", "index_mut"];
            if let Some(inner) = self.through_own(node, place.clone(), own, Some(by))? {
                return Ok(inner);
            }
            let own = ["DerefMut", "deref_mut"];
            if let Some(inner) = self.through_own(node, place.clone(), own, None)? {
                place = inner;
            }
        }
        let item = self.types.open();
        let list = Type::List(Box::new(item.clone()));
        self.same(node, &place.value.ty, &list)?;
        let at = self.value(at)?;
        if let Some((range, ends)) = self.ends(&at) {
            self.same(node, &ends, &Type::Int("usize"))?;
            let (from, to) = (
                format!("{}.start", range.text),
                format!("{}.end", range.text),
            );
            let found = format!("(Lang.cut {} {from} {to})", place.value.text);
            place.value = self.bind(&found, place.value.ty);
            let held = place.value.text.clone();
            place.path.push(Step::Slice { from, to, held });
            return Ok(place);
        }
        self.indexes(node, &at)?;
        let text = self.index(&place.value.text, &at.text);
        let at = self.held(Value { text, ty: at.ty });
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
                Step::Part { at, count } => at_now = projection(&at_now, *at, *count),
                Step::Entry { .. }
                | Step::Case { .. }
                | Step::Given { .. }
                | Step::Apart { .. } => {
                    return Err(self.unknown(node));
                }
            }
        }
        place.value.text = at_now;
        Ok(place)
    }
}
