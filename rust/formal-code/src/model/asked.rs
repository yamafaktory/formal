//! One call of what no file here holds, and the value that it gives.

use tree_sitter::Node;

use super::{
    foreign::{
        Call,
        plain,
    },
    outside::{
        COUNT,
        STATE,
        WITH,
    },
    passed::is_function,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

pub(super) const FLOATS: [&str; 2] = ["f32", "f64"];

const FLOAT_ANSWERS: [&str; 43] = [
    "abs",
    "acos",
    "acosh",
    "asin",
    "asinh",
    "atan",
    "atan2",
    "atanh",
    "cbrt",
    "ceil",
    "clamp",
    "copysign",
    "cos",
    "cosh",
    "div_euclid",
    "exp",
    "exp2",
    "exp_m1",
    "floor",
    "fract",
    "hypot",
    "ln",
    "ln_1p",
    "log",
    "log10",
    "log2",
    "max",
    "min",
    "mul_add",
    "powf",
    "powi",
    "recip",
    "rem_euclid",
    "round",
    "signum",
    "sin",
    "sinh",
    "sqrt",
    "tan",
    "tanh",
    "to_degrees",
    "to_radians",
    "trunc",
];

pub(super) const NUMBER: &str = "the number ";

impl<'t> Translator<'_, 't> {
    pub(super) fn counted(&mut self, node: Node<'t>) -> Outcome<Value> {
        let function = self.frame.function;
        if function == 0 {
            self.reach.callers.borrow_mut().insert(self.frame.closure);
            return Err(refusal(
                node,
                "a function in place calls what no file here holds",
            ));
        }
        if !self.frame.lent.contains(&COUNT) {
            let around = self.calling.iter().copied().chain([function]);
            self.reach.callers.borrow_mut().extend(around);
            return Err(refusal(node, "formal counts the calls of this function"));
        }
        Ok(Value {
            text: COUNT.to_string(),
            ty: Type::Int(STATE),
        })
    }

    /// The call that gives a value of the unknown type `ty`, and which of its values that is.
    fn giver(&self, ty: &Type) -> Option<(String, usize)> {
        let mut wanted = Vec::new();
        self.types.unknowns(ty, &mut wanted);
        let wanted = wanted.first()?;
        let given = self.handed.iter().rev().find(|(_, _, held)| {
            let mut inside = Vec::new();
            self.types.unknowns(held, &mut inside);
            inside.contains(wanted)
        });
        if let Some((caller, order, _)) = given {
            return Some((caller.clone(), *order));
        }
        self.answered(ty).map(|whole| (whole, 0))
    }

    pub(super) fn answered(&self, ty: &Type) -> Option<String> {
        let mut wanted = Vec::new();
        self.types.unknowns(ty, &mut wanted);
        let wanted = wanted.first()?;
        let found = self.answers.iter().find(|call| {
            let mut held = Vec::new();
            self.types.unknowns(&call.gives, &mut held);
            held.contains(wanted)
        });
        found.map(|call| call.whole.clone())
    }

    pub(super) fn asked(
        &mut self,
        node: Node<'t>,
        whole: String,
        values: &[Value],
        gives: Option<Type>,
        stops: bool,
    ) -> Outcome<Value> {
        let count = self.counted(node)?;
        let gives = gives
            .or_else(|| self.float_answer(&whole))
            .unwrap_or_else(|| self.types.open());
        let unnumbered = self.reach.unnumbered.borrow().contains(&node.id());
        if unnumbered {
            let answer = match self.types.head(&gives) {
                Type::Tuple(parts) if node.kind() == "call_expression" => parts.into_iter().next(),
                only => Some(only),
            };
            let answer = answer.filter(|answer| {
                matches!(self.types.head(answer), Type::Open(_)) && !self.types.is_number(answer)
            });
            if let Some(answer) = answer {
                let unknown = self.unnamed_answer(&whole, 0);
                self.types.unify(&answer, &unknown);
            }
        }
        let passes = self.passes(node);
        self.answers.push(Call {
            node,
            name: plain(&whole),
            whole,
            takes: values.iter().map(|value| value.ty.clone()).collect(),
            gives: gives.clone(),
            stops,
            changes: 0,
            fixed: Vec::new(),
            leaves: false,
            free: false,
            loose: None,
            passes,
        });
        let at = self.answers.len() - 1;
        let texts: Vec<String> = values
            .iter()
            .map(|value| format!(" {}", value.text))
            .collect();
        let action = format!("(⦃{}⦄ {}{})", at, count.text, texts.concat());
        let answer = if stops {
            self.bind(&action, gives)
        } else {
            let text = self.fresh();
            let ty = self.lean_type(&gives);
            self.line(format!("let {text} : {ty} := {action}"));
            Value { text, ty: gives }
        };
        self.tells(&format!("⦃{at}⦄"), values);
        Ok(answer)
    }

    /// Lets the answers of later unknown calls depend on `values`, which `what` got.
    pub(super) fn tells(&mut self, what: &str, values: &[Value]) {
        let passed: Vec<String> = values
            .iter()
            .map(|value| {
                if is_built(&value.text) {
                    format!("({} : {})", value.text, self.lean_type(&value.ty))
                } else {
                    value.text.clone()
                }
            })
            .collect();
        let passed = match passed.as_slice() {
            [only] => only.clone(),
            parts => format!("({})", parts.join(", ")),
        };
        self.line(format!(
            "{COUNT} := (Lang.afterCall {COUNT} \"{what}\" {passed})"
        ));
    }

    pub(super) fn asked_with(
        &mut self,
        node: Node<'t>,
        whole: String,
        values: &[Value],
        gives: Type,
        changes: usize,
    ) -> Outcome<Value> {
        let at = self.answers.len();
        let answer = self.asked(node, whole, values, Some(gives), true)?;
        self.answers[at].changes = changes;
        Ok(answer)
    }

    fn float_answer(&mut self, whole: &str) -> Option<Type> {
        let plain = whole.split(WITH).next()?;
        let (owner, name) = plain.split_once("::")?;
        if !FLOATS.contains(&owner) {
            return None;
        }
        let tests = [
            "is_finite",
            "is_infinite",
            "is_nan",
            "is_normal",
            "is_sign_negative",
            "is_sign_positive",
        ];
        match name {
            "to_bits" if owner == "f32" => Some(Type::Int("u32")),
            "to_bits" => Some(Type::Int("u64")),
            _ if tests.contains(&name) => Some(Type::Bool),
            _ => FLOAT_ANSWERS
                .contains(&name)
                .then(|| self.foreign_type(owner)),
        }
    }

    pub(super) fn unnamed_answer(&mut self, whole: &str, order: usize) -> Type {
        if whole.starts_with(NUMBER) {
            return self.foreign_type("f64");
        }
        let more = " part".repeat(order);
        self.named_later(&format!("{whole}(){more}"))
    }

    pub(super) fn float_beside(&mut self, values: &[Value]) {
        let [left, right] = values else { return };
        for (value, other) in [(left, right), (right, left)] {
            let whole = self.answered(&value.ty);
            let number = whole.is_some_and(|whole| whole.starts_with(NUMBER));
            let beside = match self.types.head(&other.ty) {
                Type::Outside(name) => FLOATS.iter().any(|float| **float == *name),
                Type::Open(_) => true,
                _ => false,
            };
            if number && beside {
                self.types.unify(&value.ty, &other.ty);
            }
        }
    }

    pub(super) fn outer_owner(&mut self, node: Node<'t>, value: &Value) -> Outcome<Option<String>> {
        if matches!(self.types.head(&value.ty), Type::Open(_)) {
            let Some((whole, order)) = self.giver(&value.ty) else {
                return Ok(None);
            };
            let ty = self.unnamed_answer(&whole, order);
            self.same(node, &value.ty, &ty)?;
        }
        let Type::Outside(owner) = self.types.head(&value.ty) else {
            return Ok(None);
        };
        let held = self.outer_types.iter().find(|(name, _)| **name == *owner);
        Ok(Some(held.map_or_else(
            || owner.to_string(),
            |(_, whole)| whole.clone(),
        )))
    }

    pub(super) fn in_branches(&mut self, node: Node<'t>, value: Value, ty: Type) -> Outcome<Value> {
        let owner = self.outer_owner(node, &value)?.unwrap_or_default();
        let whole = format!("{owner} in branches");
        self.asked(node, whole, &[value], Some(ty), false)
    }

    pub(super) fn asked_from(&mut self, node: Node<'t>, held: Value, ty: Type) -> Outcome<Value> {
        let made = Value {
            text: held.text,
            ty: ty.clone(),
        };
        let owner = self.outer_owner(node, &made)?.unwrap_or_default();
        let value = Value {
            text: made.text,
            ty: held.ty,
        };
        self.asked(node, format!("{owner}::from"), &[value], Some(ty), true)
    }

    pub(super) fn here(&self, node: Node<'t>, whole: &str) -> String {
        let place = node.start_position();
        let function = self.open.last().map_or("", String::as_str);
        format!(
            "{whole}{WITH}the code of `{function}` at {}:{}",
            place.row + 1,
            place.column + 1
        )
    }

    pub(super) fn callable(&self, node: Node<'t>) -> Option<Value> {
        let name = self.syntax.text(self.syntax.plain(node));
        let held = self.find(name).filter(|_| self.reach.open)?;
        let Type::Outside(owner) = self.types.head(&held.ty) else {
            return None;
        };
        let mut types = self.outer_types.iter();
        let whole = &types.find(|(name, _)| **name == *owner)?.1;
        is_function(whole).then_some(held)
    }

    pub(super) fn call_unknown(
        &mut self,
        node: Node<'t>,
        function: Value,
        mut values: Vec<Value>,
    ) -> Outcome<Value> {
        let whole = self.outer_owner(node, &function)?.unwrap_or_default();
        let gives = whole.split_once("->").map(|(_, gives)| gives.to_string());
        let gives = gives.and_then(|gives| self.type_named(&gives));
        values.insert(0, function);
        self.asked(node, format!("{whole} call"), &values, gives, true)
    }

    pub(super) fn turned_into(
        &mut self,
        node: Node<'t>,
        value: Value,
        wanted: Type,
    ) -> Outcome<Value> {
        let made = Value {
            text: value.text.clone(),
            ty: wanted.clone(),
        };
        let owner = self.outer_owner(node, &made)?;
        let whole = format!("{} from", owner.as_deref().unwrap_or("value"));
        self.asked(node, whole, &[value], Some(wanted), true)
    }
}

/// Whether `text` is more than a name or a number, so that Lean may need its type.
pub(super) fn is_built(text: &str) -> bool {
    let plain = |letter: char| letter.is_alphanumeric() || matches!(letter, '_' | '\'');
    text == "none" || !text.chars().all(plain)
}
