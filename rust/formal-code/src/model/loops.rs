//! A loop that ends only when its own code says so, and the calls that change what a name holds.

use tree_sitter::Node;

use super::{
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        WRITTEN,
        never,
        unit,
    },
    types::Type,
};

pub(super) const FOREVER: &str = "Lang.Forever.forever";

impl<'t> Translator<'_, 't> {
    pub(super) fn forever(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Value>> {
        let body = form.part("body").ok_or_else(|| self.unknown(node))?;
        self.enter(node, form, body)?;
        self.line(format!("for _ in {FOREVER} do"));
        self.frame.depth += 1;
        let switched = std::mem::take(&mut self.frame.switched);
        let kept = self.frame.scope.len();
        let condition = form.part("condition");
        let value = if let Some(condition) = condition {
            let steps = self.steps(condition)?;
            let test = self.test(&steps)?.unwrap_or_else(|| "true".to_string());
            let mut first = |own: &mut Self| own.after(&steps, Some(body), false);
            let mut second = |own: &mut Self| {
                own.line("break".to_string());
                Ok(Some(never()))
            };
            self.fork(node, &test, &mut first, Some(&mut second), false)?
        } else {
            self.inside(body, false)?
        };
        self.frame.scope.truncate(kept);
        self.close(value.as_ref(), false);
        self.frame.switched = switched;
        self.frame.depth -= 1;
        self.leave(body);
        let mut ends = condition.is_some();
        self.syntax.within(body, &mut |form| {
            ends |= form.kind == "break" || form.part("label").is_some();
        });
        if ends {
            return Ok(None);
        }
        self.line("none".to_string());
        Ok(Some(never()))
    }

    pub(super) fn is_changing(&self, form: &Form<'t>) -> bool {
        let receiver = form.part("receiver");
        let name = form.part("name").map(|name| self.syntax.text(name));
        let mut held = self.syntax.language.changing.keys();
        form.kind == "call"
            && receiver.is_some_and(|node| {
                self.points(node)
                    || self.is_slice(node)
                    || self.syntax.form(node).is_some_and(Form::is_place)
            })
            && held.any(|key| key.rsplit('.').next() == name)
    }

    pub(super) fn change(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        key: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        let entries = self.syntax.language.changing.get(key);
        let [change, answer @ ..] = entries.map_or(&[][..], Vec::as_slice) else {
            return Err(self.unknown(node));
        };
        let (mut values, place) = if self.points(receiver) || self.is_slice(receiver) {
            let place = self.place(receiver)?;
            let values = self.received(place.value.clone(), ("", ""), arguments)?;
            (values, place)
        } else {
            let first = self.value(receiver)?;
            let values = self.received(first, ("", ""), arguments)?;
            (values, self.place(receiver)?)
        };
        self.changeable(node, place.name)?;
        for value in &mut values {
            *value = self.held(value.clone());
        }
        values[0] = self.fixed(&values[0]);
        let answer = match answer {
            [] => unit(),
            entries => self.applied(node, key, entries, &values, arguments)?,
        };
        let change: Vec<String> = change.split(" | ").map(str::to_string).collect();
        let changed = self.applied(node, key, &change, &values, arguments)?;
        self.same(node, &changed.ty, &place.value.ty)?;
        let answer = if answer.ty == Type::Unit || answer.text == WRITTEN {
            answer
        } else {
            self.fixed(&answer)
        };
        let root = self.variable(node, place.name)?.text;
        self.store(&root, &place.with(&root, &changed.text));
        Ok(answer)
    }
}
