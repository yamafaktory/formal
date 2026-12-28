//! A chain of steps over a list that runs only for the items it reaches, as a lazy iterator does.

use tree_sitter::Node;

use super::{
    closures::LATE,
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

pub(super) fn reaches(name: &str) -> bool {
    matches!(name, "next" | "find" | "find_map" | "any" | "all")
}

impl<'t> Translator<'_, 't> {
    pub(super) fn reached(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Value> {
        let mut steps: Vec<(&str, Node<'t>)> = match arguments {
            [] => Vec::new(),
            [only] => vec![(name, *only)],
            _ => return Err(self.unknown(node)),
        };
        let mut base = self.syntax.plain(receiver);
        while let Some((held, step, before)) = self.step_of(base) {
            steps.push((held, step));
            base = self.syntax.plain(before);
        }
        let base = self.value(base)?;
        let base = self.unrolled(base);
        let Type::List(item) = self.types.head(&base.ty) else {
            return Err(refusal(node, LATE));
        };
        let base = self.fixed(&base);
        let mut item = *item;
        let mut whole: Option<String> = None;
        for (held, step) in steps.into_iter().rev() {
            let (text, next) = self.stage(step, held, &item)?;
            whole = Some(whole.map_or(text.clone(), |before| {
                format!("(Lang.after {before} {text})")
            }));
            item = next;
        }
        let whole = whole.ok_or_else(|| self.unknown(node))?;
        let text = format!("(Lang.firstHeldOrStop {} {whole})", base.text);
        let found = self.bind(&text, Type::Option(Box::new(item)));
        Ok(match name {
            "any" => Value {
                text: format!("(Option.isSome {})", found.text),
                ty: Type::Bool,
            },
            "all" => Value {
                text: format!("(Option.isNone {})", found.text),
                ty: Type::Bool,
            },
            _ => found,
        })
    }

    fn step_of(&self, node: Node<'t>) -> Option<(&'static str, Node<'t>, Node<'t>)> {
        let form = self.syntax.form(node).filter(|form| form.kind == "call")?;
        let name = self.syntax.text(form.part("name")?);
        let arguments = form.part("arguments").map(Syntax::children)?;
        let [step] = arguments.as_slice() else {
            return None;
        };
        let known = ["map", "filter", "filter_map"];
        let name = known.into_iter().find(|known| *known == name)?;
        self.is_closure(*step)
            .then_some((name, *step, form.part("receiver")?))
    }

    fn stage(&mut self, node: Node<'t>, name: &str, item: &Type) -> Outcome<(String, Type)> {
        let next = match name {
            "map" | "filter_map" | "find_map" => self.types.open(),
            _ => item.clone(),
        };
        let gives = match name {
            "map" => next.clone(),
            "filter_map" | "find_map" => Type::Option(Box::new(next.clone())),
            _ => Type::Bool,
        };
        let made = self.closure(node, std::slice::from_ref(item), &gives)?;
        let (one, held) = (self.fresh(), self.fresh());
        let run = if made.stops {
            format!("({} {one})", made.text)
        } else {
            format!("(some ({} {one}))", made.text)
        };
        let text = match name {
            "map" => format!("(Option.map some {run})"),
            "filter_map" | "find_map" => run,
            "all" => {
                format!("(Option.map (fun {held} => if {held} then none else some {one}) {run})")
            }
            _ => format!("(Option.map (fun {held} => if {held} then some {one} else none) {run})"),
        };
        let ty = self.lean_type(item);
        Ok((format!("(fun ({one} : {ty}) => {text})"), next))
    }
}
