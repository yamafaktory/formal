//! A jump out of an inner loop to an outer one, by the label of the outer one.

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
        never,
        unit,
    },
    types::Type,
};

#[derive(Clone)]
pub(super) enum Slot {
    None,
    Loop(Value),
    Block(Value),
}

impl<'t> Translator<'_, 't> {
    fn gives(&self, node: Node<'t>, label: Option<&str>, own: bool) -> bool {
        let mut found = Vec::new();
        self.given_by(node, label, own, &mut found);
        !found.is_empty()
    }

    /// Finds each value that a `break` under `node` gives to the loop or the block with `label`.
    fn given_by(&self, node: Node<'t>, label: Option<&str>, own: bool, found: &mut Vec<Node<'t>>) {
        let form = self.syntax.form(node);
        let kind = form.map_or("", |form| form.kind);
        if let Some(form) = form.filter(|form| form.kind == "break") {
            let to = form.part("label").map(|label| self.label(label));
            if to.map_or(own, |to| Some(to) == label) {
                found.extend(form.part("value"));
            }
        }
        let inner = matches!(kind, "forever" | "each" | "closure" | "function");
        for child in Syntax::children(node) {
            self.given_by(child, label, own && !inner, found);
        }
    }

    /// Whether a jump inside the loop `node` ends it, to go on after it or after an outer one.
    pub(super) fn is_left(&self, node: Node<'t>) -> bool {
        let form = self.syntax.form(node);
        let label = form.and_then(|form| form.part("label"));
        let mut inner: Vec<&str> = label.map(|label| self.label(label)).into_iter().collect();
        let own = inner.first().copied();
        let mut children = Syntax::children(node).into_iter();
        children.any(|child| self.jumps_out(child, own, true, &mut inner))
    }

    fn jumps_out(
        &self,
        node: Node<'t>,
        label: Option<&'t str>,
        own: bool,
        inner: &mut Vec<&'t str>,
    ) -> bool {
        let form = self.syntax.form(node);
        let kind = form.map_or("", |form| form.kind);
        let to = form.and_then(|form| form.part("label"));
        let to = to.map(|label| self.label(label));
        if matches!(kind, "break" | "continue") {
            let ends = kind == "break";
            let left = match to {
                Some(to) => !inner.contains(&to) || ends && Some(to) == label,
                None => own && ends,
            };
            if left {
                return true;
            }
        }
        let holds = matches!(kind, "forever" | "each" | "closure" | "function");
        let kept = inner.len();
        inner.extend(to.filter(|_| !matches!(kind, "break" | "continue")));
        let mut children = Syntax::children(node).into_iter();
        let left = children.any(|child| self.jumps_out(child, label, own && !holds, inner));
        inner.truncate(kept);
        left
    }

    pub(super) fn answers_of(&self, node: Node<'t>) -> Vec<Node<'t>> {
        let Some(form) = self.syntax.form(node) else {
            return Vec::new();
        };
        let label = form.part("label").map(|label| self.label(label));
        let own = form.kind == "forever";
        let mut found = Vec::new();
        for child in Syntax::children(node) {
            self.given_by(child, label, own, &mut found);
        }
        found
    }

    /// The name that holds what a loop or a block gives. Each way out writes it first, so nothing
    /// reads the value that it starts with.
    pub(super) fn slot(&mut self) -> Value {
        let text = self.fresh();
        let ty = self.types.open();
        self.marked.push(ty.clone());
        let start = format!("⧘{}⧙", self.marked.len() - 1);
        let shown = self.lean_type(&ty);
        self.line(format!("let mut {text} : {shown} := ({start} : {shown})"));
        Value { text, ty }
    }

    pub(super) fn loop_slot(&mut self, form: &Form<'t>, body: Node<'t>) -> Option<Value> {
        let label = form.part("label").map(|label| self.label(label));
        self.gives(body, label, true).then(|| self.slot())
    }

    pub(super) fn once(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        wanted: bool,
    ) -> Outcome<Option<Value>> {
        let label = form.part("label").map(|label| self.label(label));
        let given = wanted || self.gives(node, label, false);
        let slot = given.then(|| self.slot());
        self.enter(node, form, node)?;
        let held = slot.clone().unwrap_or_else(unit);
        if let Some(last) = self.frame.slots.last_mut() {
            *last = Slot::Block(held);
        }
        self.line("for _ in [()] do".to_string());
        self.frame.depth += 1;
        let switched = std::mem::take(&mut self.frame.switched);
        let kept = self.frame.scope.len();
        let value = self.statements(node, given)?;
        self.frame.scope.truncate(kept);
        match (&slot, &value) {
            (_, Some(value)) if value.ty == Type::Never => {}
            (Some(slot), value) => {
                let value = value.clone().unwrap_or_else(unit);
                self.same(node, &value.ty, &slot.ty)?;
                self.line(format!("{} := {}", slot.text, value.text));
                self.close(None, false);
            }
            _ => self.close(None, false),
        }
        self.frame.switched = switched;
        self.frame.depth -= 1;
        self.leave(node);
        Ok(slot)
    }

    fn jumps(&self, body: Node<'t>) -> Vec<&'t str> {
        let mut found = Vec::new();
        self.syntax.within(body, &mut |form| {
            if matches!(form.kind, "break" | "continue") {
                found.extend(form.part("label").map(|label| self.label(label)));
            }
        });
        found
    }

    fn label(&self, node: Node<'t>) -> &'t str {
        self.syntax.text(node).trim_end_matches(':').trim()
    }

    pub(super) fn enter(&mut self, node: Node<'t>, form: &Form<'t>, body: Node<'t>) -> Outcome<()> {
        let label = form.part("label").map(|label| self.label(label));
        let label = label.filter(|label| self.jumps(body).contains(label));
        let twice = |held: &Option<(&str, String)>| held.as_ref().map(|held| held.0) == label;
        if label.is_some() && self.frame.labels.iter().any(twice) {
            return Err(self.unknown(node));
        }
        let held = label.map(|label| {
            let flag = self.fresh();
            self.line(format!("let mut {flag} : Nat := 0"));
            (label, flag)
        });
        self.frame.labels.push(held);
        self.frame.slots.push(Slot::None);
        self.frame.loops += 1;
        Ok(())
    }

    pub(super) fn leave(&mut self, body: Node<'t>) {
        self.frame.loops -= 1;
        self.frame.labels.pop();
        self.frame.slots.pop();
        let jumps = self.jumps(body);
        let last = self.frame.labels.len();
        for (at, held) in self.frame.labels.clone().into_iter().enumerate() {
            let Some((_, flag)) = held.filter(|(label, _)| jumps.contains(label)) else {
                continue;
            };
            self.line(format!("if {flag} == 1 then"));
            self.nested("break");
            self.line(format!("if {flag} == 2 then"));
            if at + 1 == last {
                self.nested(&format!("{flag} := 0"));
                self.nested("continue");
            } else {
                self.nested("break");
            }
        }
    }

    fn nested(&mut self, line: &str) {
        self.frame.depth += 1;
        self.line(line.to_string());
        self.frame.depth -= 1;
    }

    fn leaves_with(
        &mut self,
        node: Node<'t>,
        slot: Option<Value>,
        given: Option<Value>,
    ) -> Outcome<()> {
        let Some(given) = given else {
            return Ok(());
        };
        let slot = slot.ok_or_else(|| self.unknown(node))?;
        self.same(node, &given.ty, &slot.ty)?;
        self.line(format!("{} := {}", slot.text, given.text));
        Ok(())
    }

    pub(super) fn jump(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Value>> {
        let label = form.part("label").map(|label| self.label(label));
        let given = form.part("value");
        let given = given.map(|value| self.value(value)).transpose()?;
        let Some(label) = label else {
            let slot = match self.frame.slots.last() {
                Some(Slot::Block(_)) => return Err(self.unknown(node)),
                Some(Slot::Loop(slot)) => Some(slot.clone()),
                _ => None,
            };
            self.leaves_with(node, slot, given)?;
            self.line(form.kind.to_string());
            return Ok(Some(never()));
        };
        let labels = &self.frame.labels;
        let named =
            |held: &Option<(&str, String)>| held.as_ref().is_some_and(|held| held.0 == label);
        let at = labels
            .iter()
            .rposition(named)
            .ok_or_else(|| self.unknown(node))?;
        let slot = match &self.frame.slots[at] {
            Slot::None => None,
            Slot::Loop(slot) | Slot::Block(slot) => Some(slot.clone()),
        };
        self.leaves_with(node, slot, given)?;
        let labels = &self.frame.labels;
        if at + 1 == labels.len() {
            self.line(form.kind.to_string());
            return Ok(Some(never()));
        }
        let flag = labels[at]
            .as_ref()
            .map_or_else(String::new, |held| held.1.clone());
        let way = if form.kind == "break" { 1 } else { 2 };
        self.line(format!("{flag} := {way}"));
        self.line("break".to_string());
        Ok(Some(never()))
    }
}
