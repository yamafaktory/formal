//! A closure on an option or a result, written as the branch that runs it.

use tree_sitter::Node;

use super::{
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::Type,
};

const SIDES: [&str; 12] = [
    "map",
    "and_then",
    "filter",
    "is_some_and",
    "is_none_or",
    "is_ok_and",
    "map_or",
    "map_or_else",
    "map_err",
    "ok_or_else",
    "or_else",
    "unwrap_or_else",
];

enum Wrap {
    Some,
    Good,
    Bad,
    Same,
}

fn wrapped(wrap: &Wrap, text: &str) -> String {
    match wrap {
        Wrap::Some => format!("(some {text})"),
        Wrap::Good => format!("(Lang.Result.ok {text})"),
        Wrap::Bad => format!("(Lang.Result.error {text})"),
        Wrap::Same => text.to_string(),
    }
}

fn kept_side(name: &str, text: &str, is_result: bool) -> String {
    match name {
        "unwrap_or_else" => text.to_string(),
        "or_else" if !is_result => wrapped(&Wrap::Some, text),
        _ => wrapped(&Wrap::Good, text),
    }
}

struct Plan<'t> {
    good: Option<(Node<'t>, Wrap)>,
    bad: Option<(Node<'t>, Wrap)>,
    otherwise: Option<Value>,
    gives: Type,
}

impl<'t> Translator<'_, 't> {
    pub(super) fn on_a_side(
        &mut self,
        node: Node<'t>,
        receiver: Node<'t>,
        name: &str,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
        let changing = arguments.iter().any(|step| self.changes_around(*step));
        if !self.checked() || !SIDES.contains(&name) || !changing {
            return Ok(None);
        }
        let owns = |step: &Node<'t>| self.owns_copies(*step) && !self.calls_outside(*step);
        if arguments.iter().any(owns) {
            return Ok(None);
        }
        let saved = self.clone();
        let value = self.value(receiver)?;
        let value = self.fixed(&value);
        let (good, bad) = match self.types.head(&value.ty) {
            Type::Option(good) => (*good, None),
            Type::Result(good, bad) => (*good, Some(*bad)),
            _ => {
                *self = saved;
                return Ok(None);
            }
        };
        let Some(plan) = self.planned(name, arguments, (&good, bad.as_ref()), &value)? else {
            *self = saved;
            return Ok(None);
        };
        let held = &value.text;
        let test = if bad.is_some() {
            format!("(!(Lang.isBad {held}))")
        } else {
            format!("(Option.isSome {held})")
        };
        let inner = if bad.is_some() {
            format!("(Option.getD (Lang.good {held}) default)")
        } else {
            format!("(Option.getD {held} default)")
        };
        let wrong = format!("(Option.getD (Lang.bad {held}) default)");
        let gives = plan.gives.clone();
        let good_item = Value {
            text: inner,
            ty: good,
        };
        let bad_item = bad.map(|ty| Value { text: wrong, ty });
        let (first, second, other) = (plan.good, plan.bad, plan.otherwise);
        let is_filter = name == "filter";
        let is_result = bad_item.is_some();
        let mut yes = |own: &mut Self| {
            let answer = match &first {
                Some((step, wrap)) => {
                    let item = own.fixed(&good_item);
                    let found = own.run_step(*step, Some(item.clone()))?;
                    if is_filter {
                        own.same(node, &found.ty, &Type::Bool)?;
                        format!("(if {} then some {} else none)", found.text, item.text)
                    } else {
                        let wanted = own.side_type(wrap, &gives, &found.ty);
                        own.same(node, &wanted, &gives)?;
                        wrapped(wrap, &found.text)
                    }
                }
                None => kept_side(name, &good_item.text, is_result),
            };
            Ok(Some(Value {
                text: answer,
                ty: gives.clone(),
            }))
        };
        let mut no = |own: &mut Self| {
            let answer = match (&second, &other) {
                (Some((step, wrap)), _) => {
                    let found = own.run_step(*step, bad_item.clone())?;
                    let wanted = own.side_type(wrap, &gives, &found.ty);
                    own.same(node, &wanted, &gives)?;
                    wrapped(wrap, &found.text)
                }
                (None, Some(value)) => value.text.clone(),
                (None, None) => match &bad_item {
                    Some(item) => wrapped(&Wrap::Bad, &item.text),
                    None => "none".to_string(),
                },
            };
            Ok(Some(Value {
                text: answer,
                ty: gives.clone(),
            }))
        };
        self.fork(node, &test, &mut yes, Some(&mut no), true)
    }

    pub(super) fn calls_outside(&self, step: Node<'t>) -> bool {
        let body = self.syntax.form(self.syntax.plain(self.closure_of(step)));
        let body = body.and_then(|form| form.part("body"));
        self.callable(step).is_some() || body.is_some_and(|body| self.needs_count(body))
    }

    fn side_type(&mut self, wrap: &Wrap, gives: &Type, found: &Type) -> Type {
        let found = Box::new(found.clone());
        match (wrap, self.types.head(gives)) {
            (Wrap::Some, _) => Type::Option(found),
            (Wrap::Good, Type::Result(_, bad)) => Type::Result(found, bad),
            (Wrap::Bad, Type::Result(good, _)) => Type::Result(good, found),
            _ => *found,
        }
    }

    fn run_step(&mut self, step: Node<'t>, item: Option<Value>) -> Outcome<Value> {
        let closure = self.syntax.plain(step);
        if let Some(function) = self.callable(closure) {
            return self.call_unknown(step, function, item.into_iter().collect());
        }
        if let Some(at) = self.held_closure(closure) {
            let kept = self.closures[at].clone();
            let inner = kept.node;
            return self.at_home(kept, |own| own.run_step(inner, item));
        }
        if let Some((name, function)) = self.own_function(closure) {
            if let Some(item) = item {
                return self.staged(step, "map", item);
            }
            let done = self.translated(step, name, function, None)?;
            return self.run(step, &done, &[], Vec::new(), &[], 0);
        }
        let form = self
            .syntax
            .form(closure)
            .filter(|form| form.kind == "closure");
        let form = form.ok_or_else(|| self.unknown(step))?;
        if Syntax::taken(form).is_empty() {
            let body = form.part("body").ok_or_else(|| self.unknown(step))?;
            if self.leaves_inside(body) {
                let result = form.part("result").map(|ty| self.ty(ty)).transpose()?;
                return self.inlined_once(closure, body, Vec::new(), result);
            }
            let kept = self.frame.scope.len();
            let value = self.body_answer(body)?;
            self.frame.scope.truncate(kept);
            let value = value.filter(|value| value.ty != Type::Never);
            let value = value.ok_or_else(|| self.unknown(step))?;
            return Ok(self.fixed(&value));
        }
        let item = item.ok_or_else(|| self.unknown(step))?;
        self.staged(step, "map", item)
    }

    fn planned(
        &mut self,
        name: &str,
        arguments: &[Node<'t>],
        (good, bad): (&Type, Option<&Type>),
        value: &Value,
    ) -> Outcome<Option<Plan<'t>>> {
        let open = self.types.open();
        let item = |ty: &Type| Box::new(ty.clone());
        let truth = |text: &str| Value {
            text: text.to_string(),
            ty: Type::Bool,
        };
        let plan = |good, bad, otherwise, gives| Plan {
            good,
            bad,
            otherwise,
            gives,
        };
        Ok(Some(match (name, arguments, bad) {
            ("map", [step], None) => plan(
                Some((*step, Wrap::Some)),
                None,
                None,
                Type::Option(item(&open)),
            ),
            ("map", [step], Some(bad)) => {
                let gives = Type::Result(item(&open), item(bad));
                plan(Some((*step, Wrap::Good)), None, None, gives)
            }
            ("and_then", [step], None) => plan(
                Some((*step, Wrap::Same)),
                None,
                None,
                Type::Option(item(&open)),
            ),
            ("and_then", [step], Some(bad)) => {
                let gives = Type::Result(item(&open), item(bad));
                plan(Some((*step, Wrap::Same)), None, None, gives)
            }
            ("filter", [step], None) => {
                plan(Some((*step, Wrap::Same)), None, None, value.ty.clone())
            }
            ("is_some_and", [step], None) | ("is_ok_and", [step], Some(_)) => {
                let other = Some(truth("false"));
                plan(Some((*step, Wrap::Same)), None, other, Type::Bool)
            }
            ("is_none_or", [step], None) => {
                let other = Some(truth("true"));
                plan(Some((*step, Wrap::Same)), None, other, Type::Bool)
            }
            ("map_or", [other, step], _) => {
                let other = self.value(*other)?;
                let other = self.fixed(&other);
                let gives = other.ty.clone();
                plan(Some((*step, Wrap::Same)), None, Some(other), gives)
            }
            ("map_or_else", [other, step], _) => plan(
                Some((*step, Wrap::Same)),
                Some((*other, Wrap::Same)),
                None,
                open,
            ),
            ("map_err", [step], Some(_)) | ("ok_or_else", [step], None) => {
                let gives = Type::Result(item(good), item(&open));
                plan(None, Some((*step, Wrap::Bad)), None, gives)
            }
            ("or_else", [step], None) => {
                plan(None, Some((*step, Wrap::Same)), None, value.ty.clone())
            }
            ("or_else", [step], Some(_)) => {
                let gives = Type::Result(item(good), item(&open));
                plan(None, Some((*step, Wrap::Same)), None, gives)
            }
            ("unwrap_or_else", [step], _) => {
                plan(None, Some((*step, Wrap::Same)), None, good.clone())
            }
            _ => return Ok(None),
        }))
    }
}
