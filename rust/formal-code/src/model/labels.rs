//! A jump out of an inner loop to an outer one, by the label of the outer one.

use tree_sitter::Node;

use super::{
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
        never,
    },
};

impl<'t> Translator<'_, 't> {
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
        self.frame.loops += 1;
        Ok(())
    }

    pub(super) fn leave(&mut self, body: Node<'t>) {
        self.frame.loops -= 1;
        self.frame.labels.pop();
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

    pub(super) fn jump(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Value>> {
        let Some(label) = form.part("label").map(|label| self.label(label)) else {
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
