//! An operator that the code defines itself for one of its types, read as a call of that function.

use tree_sitter::Node;

use super::{
    order::ORDER,
    syntax::Form,
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::Type,
};

const TWO: [(&str, &str, &str); 10] = [
    ("+", "Add", "add"),
    ("-", "Sub", "sub"),
    ("*", "Mul", "mul"),
    ("/", "Div", "div"),
    ("%", "Rem", "rem"),
    ("&", "BitAnd", "bitand"),
    ("|", "BitOr", "bitor"),
    ("^", "BitXor", "bitxor"),
    ("<<", "Shl", "shl"),
    (">>", "Shr", "shr"),
];
const CHANGING: [(&str, &str, &str); 10] = [
    ("+=", "AddAssign", "add_assign"),
    ("-=", "SubAssign", "sub_assign"),
    ("*=", "MulAssign", "mul_assign"),
    ("/=", "DivAssign", "div_assign"),
    ("%=", "RemAssign", "rem_assign"),
    ("&=", "BitAndAssign", "bitand_assign"),
    ("|=", "BitOrAssign", "bitor_assign"),
    ("^=", "BitXorAssign", "bitxor_assign"),
    ("<<=", "ShlAssign", "shl_assign"),
    (">>=", "ShrAssign", "shr_assign"),
];

fn named(signs: &[(&str, &'static str, &'static str)], sign: &str) -> Option<[&'static str; 2]> {
    let mut signs = signs.iter();
    let (_, held, name) = signs.find(|(held, ..)| *held == sign)?;
    Some([held, name])
}

impl<'t> Translator<'_, 't> {
    fn is_of(&self, function: Node<'t>, wanted: &str) -> bool {
        let held = self
            .around(function)
            .and_then(|held| self.syntax.form(held));
        let held = held.and_then(|form| form.part("trait"));
        held.is_some_and(|held| {
            let held = self.syntax.text(held);
            let held = held.split('<').next().unwrap_or(held).trim();
            held.rsplit("::").next() == Some(wanted)
        })
    }

    pub(super) fn redefines(&self, wanted: &str, name: &str) -> bool {
        let functions = self.syntax.named("function", name);
        self.syntax.has_modules() && functions.iter().any(|held| self.is_of(*held, wanted))
    }

    fn takes(&mut self, function: Node<'t>, values: &[Value]) -> bool {
        let owner = self.owner(function);
        let held = values.first().and_then(|value| self.types.name(&value.ty));
        let other = match &held {
            Some(held) => {
                let name = self
                    .syntax
                    .text(function.child_by_field_name("name").unwrap_or(function));
                !self.owned(Some(held), name).contains(&function)
            }
            None => owner.is_some_and(|owner| {
                let from = self.syntax.module_of(function);
                let kinds = ["record", "choice"];
                !self
                    .syntax
                    .items(&kinds, &from, self.syntax.text(owner))
                    .is_empty()
            }),
        };
        if other {
            return false;
        }
        let around = self
            .around(function)
            .and_then(|held| self.syntax.form(held));
        let generic = around.is_some_and(|form| form.part("generic").is_some());
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(function));
        let generics = std::mem::take(&mut self.generics);
        let own = owner.and_then(|owner| self.ty(owner).ok());
        let around = std::mem::replace(&mut self.frame.owner, own);
        let signature = self.signature(function);
        self.frame.owner = around;
        self.generics = generics;
        self.from = from;
        let Ok(signature) = signature else {
            return generic && held.is_some();
        };
        let taken = &signature.parameters;
        taken.len() == values.len()
            && taken.iter().zip(values).all(|((_, ty), value)| {
                let number = self.types.is_number(&value.ty);
                let fits = |ty: &Type| !number || matches!(self.types.head(ty), Type::Int(_));
                ty.as_ref()
                    .is_some_and(|ty| fits(ty) && self.alike(ty, &value.ty))
            })
    }

    /// The function `name` that an implementation of the trait `wanted` gives for these values.
    pub(super) fn of_library_trait(
        &mut self,
        node: Node<'t>,
        [wanted, name]: [&str; 2],
        values: &[Value],
    ) -> Outcome<Option<Node<'t>>> {
        let functions = self.syntax.named("function", name);
        let mut found = Vec::new();
        for function in functions {
            if self.is_of(function, wanted) && self.takes(function, values) {
                found.push(function);
            }
        }
        match found.as_slice() {
            [] => Ok(None),
            [only] => Ok(Some(*only)),
            _ => Err(self.unknown(node)),
        }
    }

    fn run_own(
        &mut self,
        node: Node<'t>,
        [wanted, name]: [&'static str; 2],
        values: &[Value],
    ) -> Outcome<Option<Value>> {
        let Some(function) = self.of_library_trait(node, [wanted, name], values)? else {
            return Ok(None);
        };
        let done = self.copied_for(node, name, function, values, Vec::new())?;
        self.run(node, &done, &[], values.to_vec(), &[], 0)
            .map(Some)
    }

    pub(super) fn own_operator(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        values: &[Value],
    ) -> Outcome<Option<Value>> {
        let sign = form.part("operator").map(|sign| self.syntax.text(sign));
        let sign = sign.or(form.setting("operator")).unwrap_or_default();
        if let Some(function) = named(&TWO, sign) {
            return if self.redefines(function[0], function[1]) {
                self.run_own(node, function, values)
            } else {
                Ok(None)
            };
        }
        match sign {
            "==" | "!=" if self.redefines("PartialEq", "eq") => {
                self.own_equality(node, sign, values)
            }
            "<" | "<=" | ">" | ">=" if self.redefines("PartialOrd", "partial_cmp") => {
                self.own_comparison(node, sign, values)
            }
            "min" | "max" if self.redefines("Ord", "cmp") => {
                if self.redefines("Ord", sign) {
                    return Err(self.unknown(node));
                }
                let Some(order) = self.run_own(node, ["Ord", "cmp"], values)? else {
                    return Ok(None);
                };
                let wanted = self.order(node)?;
                self.same(node, &order.ty, &wanted)?;
                let (first, second) = if sign == "max" { (0, 1) } else { (1, 0) };
                let (first, second) = (&values[first].text, &values[second].text);
                let order = &order.text;
                Ok(Some(Value {
                    text: format!("(if {order} == {ORDER}.Greater then {first} else {second})"),
                    ty: values[0].ty.clone(),
                }))
            }
            _ => Ok(None),
        }
    }

    fn own_equality(
        &mut self,
        node: Node<'t>,
        sign: &str,
        values: &[Value],
    ) -> Outcome<Option<Value>> {
        if self.redefines("PartialEq", "ne") {
            return Err(self.unknown(node));
        }
        let held = self.run_own(node, ["PartialEq", "eq"], values)?;
        if let Some(value) = &held {
            self.same(node, &value.ty, &Type::Bool)?;
        }
        Ok(held.map(|value| match sign {
            "==" => value,
            _ => Value {
                text: format!("(!{})", value.text),
                ..value
            },
        }))
    }

    fn own_comparison(
        &mut self,
        node: Node<'t>,
        sign: &str,
        values: &[Value],
    ) -> Outcome<Option<Value>> {
        let given = ["lt", "le", "gt", "ge"];
        if given.iter().any(|name| self.redefines("PartialOrd", name)) {
            return Err(self.unknown(node));
        }
        let Some(value) = self.run_own(node, ["PartialOrd", "partial_cmp"], values)? else {
            return Ok(None);
        };
        let order = self.order(node)?;
        self.same(node, &value.ty, &Type::Option(Box::new(order)))?;
        Ok(Some({
            let is = |case: &str| format!("{} == (some {ORDER}.{case})", value.text);
            let text = match sign {
                "<" => is("Less"),
                ">" => is("Greater"),
                "<=" => format!("{} || {}", is("Less"), is("Equal")),
                _ => format!("{} || {}", is("Greater"), is("Equal")),
            };
            Value {
                text: format!("({text})"),
                ty: Type::Bool,
            }
        }))
    }

    /// The function that reads a value of `ty` from a text, when the code writes it.
    pub(super) fn reads_text(&self, ty: &Type) -> Option<Node<'t>> {
        let name = self.types.name(ty)?;
        match self.owned(Some(&name), "from_str")[..] {
            [only] if self.is_of(only, "FromStr") => Some(only),
            _ => None,
        }
    }

    pub(super) fn own_sign(
        &mut self,
        node: Node<'t>,
        kind: &str,
        value: &Value,
    ) -> Outcome<Option<Value>> {
        let function = if kind == "not" {
            ["Not", "not"]
        } else {
            ["Neg", "neg"]
        };
        if !self.redefines(function[0], function[1]) {
            return Ok(None);
        }
        self.run_own(node, function, std::slice::from_ref(value))
    }

    pub(super) fn own_index(&mut self, node: Node<'t>, values: &[Value]) -> Outcome<Option<Value>> {
        if !self.redefines("Index", "index") {
            return Ok(None);
        }
        self.run_own(node, ["Index", "index"], values)
    }

    /// The value that `value` stands for through the `Deref` that the code writes for its type.
    pub(super) fn dereferenced(&mut self, node: Node<'t>, value: &Value) -> Outcome<Option<Value>> {
        if !self.redefines("Deref", "deref") {
            return Ok(None);
        }
        self.run_own(node, ["Deref", "deref"], std::slice::from_ref(value))
    }

    /// Runs the function behind `place += value` when the code writes one for these types.
    pub(super) fn own_update(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<bool> {
        let sign = form.part("operator").map(|sign| self.syntax.text(sign));
        let Some([wanted, name]) = sign.and_then(|sign| named(&CHANGING, sign)) else {
            return Ok(false);
        };
        let place = form.part("name").or(form.part("place"));
        let (Some(place), Some(value)) = (place, form.part("value")) else {
            return Ok(false);
        };
        if !self.redefines(wanted, name) {
            return Ok(false);
        }
        let mut all = vec![place, value];
        let (lines, fresh) = (self.frame.lines.len(), self.fresh);
        let values = self.values(&all)?;
        self.frame.lines.truncate(lines);
        self.fresh = fresh;
        let Some(function) = self.of_library_trait(node, [wanted, name], &values)? else {
            return Ok(false);
        };
        let lent = self.inner_arguments(node, &mut all)?;
        let values = self.values(&all)?;
        let done = self.copied_for(node, name, function, &values, Vec::new())?;
        self.run(node, &done, &all, values, &lent, 0)?;
        Ok(true)
    }
}
