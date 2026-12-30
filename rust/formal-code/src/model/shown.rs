//! A value of a type of the code, written by the `fmt` that the code gives it.

use tree_sitter::Node;

use super::{
    lean::escaped,
    text::of_letters,
    translate::{
        Outcome,
        Translator,
        Value,
        wrote,
    },
    types::{
        Type,
        Units,
    },
};

pub(super) enum Part {
    Text(String),
    Own(String),
}

impl<'t> Translator<'_, 't> {
    pub(super) fn display_of(&self, ty: &Type) -> Option<Node<'t>> {
        if !self.checked() || !self.syntax.has_modules() {
            return None;
        }
        let name = self.types.name(ty)?;
        let found = self.owned(Some(&name), "fmt");
        let mut found = found
            .into_iter()
            .filter(|function| self.trait_of(*function).as_deref() == Some("Display"));
        found.next().filter(|_| found.next().is_none())
    }

    pub(super) fn own_text(
        &mut self,
        node: Node<'t>,
        function: Node<'t>,
        value: &Value,
    ) -> Outcome<String> {
        let place = Value {
            text: "[]".to_string(),
            ty: Type::Text(Units::Characters),
        };
        let values = [value.clone(), place];
        let done = self.copied_for(node, "fmt", function, &values, Vec::new())?;
        if done.parameters.len() != 2 || done.lent != [1] || done.result != wrote() {
            return Err(self.unknown(node));
        }
        self.same(node, &value.ty, &done.parameters[0])?;
        Ok(format!("{} ({}, [])", escaped(&done.name), value.text))
    }

    pub(super) fn all_written(&mut self, parts: &[Part]) -> String {
        let parts: Vec<String> = parts
            .iter()
            .map(|part| match part {
                Part::Text(text) => format!("(fun _ => some (.ok (), {text}))"),
                Part::Own(action) => format!("(fun _ => {action})"),
            })
            .collect();
        let text = format!("(Lang.wroteAll [{}])", parts.join(", "));
        let ty = Type::Tuple(vec![wrote(), Type::Text(Units::Characters)]);
        self.bind(&text, ty).text
    }

    pub(super) fn whole_text(&mut self, parts: &[Part]) -> Value {
        let ty = Type::Text(Units::Characters);
        let mut texts = Vec::new();
        for part in parts {
            if let Part::Text(text) = part {
                texts.push(text.clone());
            }
        }
        if texts.len() < parts.len() {
            let held = self.all_written(parts);
            return self.bind(&format!("(Lang.fullyWritten {held})"), ty);
        }
        let text = match texts.as_slice() {
            [] => of_letters(""),
            [only] => only.clone(),
            _ => format!("({})", texts.join(" ++ ")),
        };
        Value { text, ty }
    }

    pub(super) fn made_text(
        &mut self,
        node: Node<'t>,
        name: &str,
        receiver: Node<'t>,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        if name != "to_string" || !arguments.is_empty() || !self.checked() {
            return Ok(None);
        }
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let value = self.value(receiver)?;
        let own = self.types.name(&value.ty);
        let own = own.is_some_and(|own| !self.owned(Some(&own), name).is_empty());
        if let Some(function) = self.display_of(&value.ty).filter(|_| !own) {
            let part = Part::Own(self.own_text(node, function, &value)?);
            return Ok(Some(self.whole_text(&[part])));
        }
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        Ok(None)
    }
}
