//! Types and functions that no file of the model holds: a type without a meaning, and answers that
//! nothing is known about. A running number tells one call from every other one.

use std::{
    cell::RefCell,
    collections::{
        HashMap,
        HashSet,
    },
    fmt::Write,
    rc::Rc,
};

use tree_sitter::Node;

use super::{
    Refusal,
    lean::{
        escaped,
        typed,
    },
    modules::ORDERS,
    passed::is_function,
    patterns::Found,
    shared::{
        Writers,
        never_stops,
        without_literals,
    },
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        projection,
        width_of,
    },
};

pub(super) const COUNT: &str = "outside'";

const STOPS: [&str; 6] = [
    "expect",
    "expect_err",
    "unwrap",
    "unwrap_err",
    "unwrap_unchecked",
    "index",
];

const MARKS: [(&str, &str); 11] = [
    ("==", "eq"),
    ("!=", "ne"),
    ("<", "lt"),
    ("<=", "le"),
    (">", "gt"),
    (">=", "ge"),
    ("+", "add"),
    ("-", "sub"),
    ("*", "mul"),
    ("/", "div"),
    ("%", "rem"),
];

pub(super) const WITH: &str = " with ";
pub(super) const UNSIZED: &str = "dyn ";
const UNKNOWN_TYPE: &str = "the unknown type";

const FLOATS: [&str; 2] = ["f32", "f64"];
const QUOTES: [&str; 4] = [
    "parse_quote",
    "parse_quote_spanned",
    "quote",
    "quote_spanned",
];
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
const NUMBER: &str = "the number ";

pub(super) const MACROS: [(&[&str], &str); 8] = [
    (
        &[
            "concat",
            "env",
            "file",
            "format",
            "format_args",
            "include_str",
            "module_path",
            "stringify",
        ],
        "text",
    ),
    (&["include_bytes"], "bytes"),
    (&["cfg", "is_x86_feature_detected"], "truth"),
    (&["column", "line"], "number"),
    (
        &[
            "debug", "eprint", "eprintln", "error", "info", "print", "println", "trace", "warn",
        ],
        "nothing",
    ),
    (&["json"], "value"),
    (&["anyhow", "eyre", "option_env"], "unknown"),
    (&QUOTES, "unknown"),
];

const PRELUDE: [&str; 6] = ["Box", "Option", "Result", "String", "Vec", "str"];

const LEAVES: [&str; 5] = [
    "abort",
    "exit",
    "panic_any",
    "resume_unwind",
    "unreachable_unchecked",
];

#[derive(Clone, Default)]
pub(super) struct Reach {
    pub(super) open: bool,
    pub(super) callers: Rc<RefCell<HashSet<usize>>>,
    pub(super) blanks: Rc<RefCell<HashMap<usize, Refusal>>>,
    pub(super) hopeless: Rc<RefCell<HashSet<usize>>>,
    pub(super) written: Rc<RefCell<HashSet<(usize, String)>>>,
    pub(super) handles: Rc<RefCell<HashMap<usize, String>>>,
}

impl Reach {
    pub(super) fn size(&self) -> usize {
        self.callers.borrow().len()
            + self.blanks.borrow().len()
            + self.hopeless.borrow().len()
            + self.written.borrow().len()
            + self.handles.borrow().len()
    }
}

#[derive(Clone)]
pub(super) struct Call<'t> {
    node: Node<'t>,
    whole: String,
    name: String,
    takes: Vec<Type>,
    gives: Type,
    stops: bool,
    changes: usize,
}

#[derive(Clone, PartialEq)]
pub(super) struct Foreign {
    whole: String,
    name: String,
    takes: Vec<Type>,
    gives: Type,
    stops: bool,
}

fn plain(text: &str) -> String {
    let (head, more) = text.split_once(WITH).unwrap_or((text, ""));
    let answers = more.matches("()").count();
    let text = format!("{head}{}", "()".repeat(answers)).replace("()", " answer ");
    let mut name = String::new();
    for letter in text.chars() {
        if letter.is_ascii_alphanumeric() {
            name.push(letter);
        } else if !name.ends_with('_') {
            name.push('_');
        }
    }
    let name = name.trim_matches('_');
    if name.starts_with(|letter: char| letter.is_ascii_alphabetic()) {
        name.to_string()
    } else {
        format!("value_{name}").trim_end_matches('_').to_string()
    }
}

pub(super) fn fitted(ty: &Type, value: &str, depth: usize) -> Option<String> {
    let item = format!("y{depth}");
    let inside = |ty: &Type| fitted(ty, &item, depth + 1);
    Some(match ty {
        Type::Int(name) => format!("({}.wrap {value})", width_of(name)?.name),
        Type::Option(inner) => format!("(Option.map (fun {item} => {}) {value})", inside(inner)?),
        Type::List(inner) => format!("(List.map (fun {item} => {}) {value})", inside(inner)?),
        Type::Named(_, inner) => fitted(inner, value, depth)?,
        Type::Tuple(parts) => {
            let texts = parts.iter().enumerate().map(|(at, ty)| {
                let part = projection(value, at, parts.len());
                let kept = fitted(ty, &part, depth);
                (kept.is_some(), kept.unwrap_or(part))
            });
            let texts: Vec<(bool, String)> = texts.collect();
            if !texts.iter().any(|(kept, _)| *kept) {
                return None;
            }
            let texts: Vec<String> = texts.into_iter().map(|(_, text)| text).collect();
            format!("({})", texts.join(", "))
        }
        _ => return None,
    })
}

impl Foreign {
    fn render(&self) -> String {
        let name = &self.name;
        let mut heads = "(n : Int)".to_string();
        let mut names = "n".to_string();
        for (at, ty) in self.takes.iter().enumerate() {
            let _ = write!(heads, " (x{at} : {})", ty.lean());
            let _ = write!(names, " x{at}");
        }
        let stops = if self.stops {
            ", or `none` when it stops"
        } else {
            ""
        };
        let doc = format!(
            "/-- What {} answers{stops}. Nothing here says how. `n` counts the calls. -/\n",
            spoken(&self.whole)
        );
        let gives = self.gives.lean();
        let gives = if self.stops {
            format!("Option {gives}")
        } else {
            gives
        };
        let value = format!("({name}.any {names})");
        let kept = if self.stops {
            let inner = fitted(&self.gives, "y", 0);
            inner.map(|inner| format!("(Option.map (fun y => {inner}) {value})"))
        } else {
            fitted(&self.gives, &value, 0)
        };
        match kept {
            Some(kept) => format!(
                "opaque {name}.any {heads} : {gives}\n\n{doc}def {name} {heads} : {gives} := {kept}\n\n"
            ),
            None => format!("{doc}opaque {name} {heads} : {gives}\n\n"),
        }
    }
}

fn spoken(whole: &str) -> String {
    let said = match whole.split_once(WITH) {
        Some((head, more)) => format!("`{head}` with {more}"),
        None => format!("`{whole}`"),
    };
    commented(&said)
}

pub(super) fn commented(text: &str) -> String {
    text.replace("-/", "- /").replace("/-", "/ -")
}

pub(super) fn declarations(types: &[(String, String)]) -> String {
    let mut text = String::new();
    for (name, whole) in types {
        let more = if whole.contains(WITH) {
            "which formal knows nothing about"
        } else {
            "which no file here holds"
        };
        let _ = write!(
            text,
            "/-- A value of {}, {more}. `id` says which value it is, not what it holds: two equal \
             ones can hold different things at different times. -/\nstructure {name} where\n  id : \
             Nat\n  deriving DecidableEq, Repr, Inhabited\n\n",
            spoken(whole)
        );
    }
    text
}

pub(super) fn functions(found: &[Foreign]) -> String {
    found.iter().map(Foreign::render).collect()
}

impl<'t> Translator<'_, 't> {
    /// Whether the code names something of its own that no file here holds, such as a type that a
    /// macro makes.
    fn is_missing(&self, path: &str) -> bool {
        let base = path.split('<').next().unwrap_or(path).trim();
        let mut words = base.trim_end_matches("::").split("::");
        let letters = |word: &str| {
            word.chars()
                .all(|held| held.is_alphanumeric() || held == '_')
        };
        let first = base.split("::").next().unwrap_or(base);
        let given = |word: &str| self.generics.iter().any(|(held, _)| *held == word);
        let known = PRELUDE.contains(&first) || width_of(first).is_some() || self.knows(base);
        let last = base.rsplit("::").next().unwrap_or(base);
        let kinds = [
            "record",
            "choice",
            "alias",
            "shortened",
            "unlike",
            "function",
            "constant",
        ];
        !known
            && !matches!(first, "Self" | "")
            && words.all(|word| letters(word) && !word.is_empty() && !given(word))
            && self.look(&kinds, base).is_empty()
            && kinds
                .iter()
                .all(|kind| self.syntax.named(kind, last).is_empty())
    }

    fn is_outside(&self, path: &str) -> bool {
        let path = path.trim_start_matches("::");
        let base = path.split('<').next().unwrap_or(path).trim();
        let first = base.split("::").next().unwrap_or(base);
        let word = |word: &str| {
            !word.is_empty()
                && word
                    .chars()
                    .all(|letter| letter.is_alphanumeric() || letter == '_')
        };
        let given = |name: &str| self.generics.iter().any(|(held, _)| *held == name);
        if !base.trim_end_matches("::").split("::").all(word)
            || matches!(first, "crate" | "self" | "super" | "Self")
            || width_of(first).is_some()
            || ORDERS.contains(&base)
            || path
                .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
                .any(|word| given(word) || word == "Self" || word == "impl" || word == "fn")
        {
            return false;
        }
        let kinds = [
            "record",
            "choice",
            "alias",
            "shortened",
            "unlike",
            "function",
            "constant",
        ];
        let own = !self.look(&kinds, base).is_empty() || !self.look(&kinds, first).is_empty();
        if own || self.syntax.is_own_module(&self.from, first) {
            return false;
        }
        match self.syntax.imported(&self.from, first) {
            Some(whole) => {
                let root = whole.split("::").next().unwrap_or_default().to_string();
                !matches!(root.as_str(), "crate" | "self" | "super")
                    && !self.syntax.is_own_module(&self.from, &root)
            }
            None => {
                base.contains("::")
                    && (PRELUDE.contains(&first)
                        || first.starts_with(|letter: char| letter.is_lowercase()))
            }
        }
    }

    fn whole_path(&self, path: &str) -> String {
        let path = path.trim_start_matches("::");
        let (first, rest) = match path.find("::") {
            Some(at) => path.split_at(at),
            None => path.split_at(path.find('<').unwrap_or(path.len())),
        };
        match self.syntax.imported(&self.from, first) {
            Some(found) => format!("{found}{rest}"),
            None => path.to_string(),
        }
    }

    pub(super) fn outside_type(&mut self, node: Node<'t>) -> Option<Type> {
        let text = self.syntax.text(node).trim_start_matches('&').trim();
        let known = matches!(
            node.kind(),
            "type_identifier" | "scoped_type_identifier" | "generic_type"
        );
        let plain = node.kind() == "pointer_type" || FLOATS.contains(&text);
        if self.reach.open && plain {
            return Some(self.foreign_type(text));
        }
        if self.reach.open
            && node.kind() == "array_type"
            && let Some(item) = node.child_by_field_name("element")
        {
            return self.ty(item).ok().map(|ty| Type::List(Box::new(ty)));
        }
        if self.reach.open && node.kind() == "dynamic_type" {
            return Some(self.foreign_type(text));
        }
        if !self.reach.open || !known || !self.is_outside(text) {
            return None;
        }
        let whole = self.whole_path(text);
        let head = whole.split('<').next().unwrap_or_default().trim_end();
        if head.rsplit("::").next() == Some("Result") {
            let arguments = node.child_by_field_name("type_arguments");
            let mut cursor = node.walk();
            let arguments: Vec<Node<'t>> =
                arguments.map_or_else(Vec::new, |held| held.named_children(&mut cursor).collect());
            let good = match arguments.as_slice() {
                [] => Type::Unit,
                [good, ..] => self.ty(*good).ok()?,
            };
            let bad = match arguments.as_slice() {
                [_, bad] => self.ty(*bad).ok()?,
                _ => self.foreign_type(&format!("{}Error", head.strip_suffix("Result")?)),
            };
            return Some(Type::Result(Box::new(good), Box::new(bad)));
        }
        Some(self.foreign_type(&whole))
    }

    pub(super) fn foreign_type(&mut self, whole: &str) -> Type {
        let whole: String = whole.split_whitespace().collect::<Vec<_>>().join(" ");
        let found = self.outer_types.iter().find(|(_, held)| *held == whole);
        let name = found.map(|(name, _)| name.clone());
        let name = name.unwrap_or_else(|| {
            let mut name = typed(&plain(&whole));
            if whole.contains(UNKNOWN_TYPE) {
                name.push_str("_part");
            }
            let kinds = ["record", "choice", "alias"].iter();
            let own = kinds
                .flat_map(|kind| self.syntax.named(kind, &name))
                .count()
                > 0;
            if own {
                name.push('\'');
            }
            while self.outer_types.iter().any(|(held, _)| *held == name)
                || self.foreigners.iter().any(|held| held.name == name)
            {
                name.push('\'');
            }
            self.outer_types.push((name.clone(), whole));
            name
        });
        Type::Outside(name.into())
    }

    pub(super) fn needs_count(&self, function: Node<'t>) -> bool {
        self.reach.callers.borrow().contains(&function.id())
    }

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
            ty: Type::Int("int"),
        })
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

    /// The unknown type that `name` stands for: a parameter of the code, or `Self`.
    fn unknown_owner(&self, name: &str) -> Option<String> {
        let held = self.generics.iter().find(|(held, _)| *held == name);
        let own = self.frame.owner.as_ref().filter(|_| name == "Self");
        let Type::Outside(owner) = self.types.head(held.map(|(_, ty)| ty).or(own)?) else {
            return None;
        };
        let whole = self.outer_types.iter().find(|(held, _)| **held == *owner);
        whole.map(|(_, whole)| whole.clone())
    }

    fn outside_whole(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Called>> {
        let given = form.part("given").map(|given| self.syntax.text(given));
        let called = self.outside_name(node, form)?;
        Ok(called.map(|called| Called {
            whole: called.whole + given.unwrap_or_default(),
            ..called
        }))
    }

    fn outside_name(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Called>> {
        let Some(name) = form.part("name") else {
            return Ok(None);
        };
        let text = self.syntax.text(name);
        if let Some(ty) = form.part("type") {
            let path = self.syntax.text(ty);
            let whole = format!("{path}::{text}");
            if let Some(owner) = self.unknown_owner(path) {
                return Ok(Some(Called {
                    gives: None,
                    whole: format!("{owner}::{text}"),
                    receiver: None,
                    stops: !self.syntax.named("function", text).is_empty(),
                }));
            }
            if form.part("trait").is_some() {
                return Ok(None);
            }
            let outside = self.is_outside(&whole);
            let missing = !outside && self.is_missing(path) && self.is_missing(&whole);
            return Ok((missing || outside).then(|| Called {
                whole: self.whole_path(&whole),
                receiver: None,
                gives: None,
                stops: missing,
            }));
        }
        let Some(receiver) = form.part("receiver") else {
            let free = self.find(text).is_none() && !self.frame.locals.contains(&text);
            let outside = free && self.is_outside(text);
            let missing = free && !outside && self.is_missing(text);
            return Ok((missing || outside).then(|| Called {
                whole: self.whole_path(text),
                receiver: None,
                gives: None,
                stops: missing,
            }));
        };
        let value = self.value(receiver)?;
        let Some(whole) = self.outer_owner(node, &value)? else {
            return Ok(self.added_method(receiver, value, text));
        };
        let own = !whole.starts_with("dyn ") && !self.syntax.named("function", text).is_empty();
        Ok(Some(Called {
            gives: self.promised_by(&whole, text),
            whole: format!("{whole}::{text}"),
            receiver: Some(value),
            stops: own || STOPS.contains(&text),
        }))
    }

    fn added_method(&self, receiver: Node<'t>, value: Value, name: &str) -> Option<Called> {
        let kind = self.kind_of(&value)?;
        let root = self.root(receiver);
        let held =
            root.and_then(|root| self.frame.scope.iter().rev().find(|held| held.name == root));
        let still = held.map_or(root.is_none(), |held| held.fixed);
        let known = self.knows(&format!("{kind}.{name}"))
            || self
                .syntax
                .language
                .changing
                .keys()
                .any(|key| key.rsplit('.').next() == Some(name));
        let own = !self.syntax.named("function", name).is_empty();
        (still && !known && !own && !self.points(receiver)).then(|| Called {
            whole: format!("{kind}::{name}"),
            receiver: Some(value),
            gives: None,
            stops: false,
        })
    }

    pub(super) fn outside_call(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
    ) -> Outcome<Option<Value>> {
        if form.part("type").is_none()
            && form.part("receiver").is_none()
            && let Some(name) = form.part("name")
            && let Some(function) = self.callable(name)
        {
            let values = form.part("arguments");
            let values = self.values(&values.map_or_else(Vec::new, Syntax::children))?;
            return self.call_unknown(node, function, values).map(Some);
        }
        if let Some(value) = self.explained(node, form)? {
            return Ok(Some(value));
        }
        let Ok(Some(called)) = self.outside_whole(node, form) else {
            return Ok(None);
        };
        let last = called.whole.rsplit("::").next().unwrap_or_default();
        if LEAVES.contains(&last) {
            return Ok(None);
        }
        let arguments = form.part("arguments");
        let arguments = arguments.map_or_else(Vec::new, Syntax::children);
        if arguments.iter().any(|argument| self.is_closure(*argument))
            && let Some(name) = form.part("name")
            && self.knows(&format!("list.{}", self.syntax.text(name)))
            && let (Some(receiver), Some(value)) = (form.part("receiver"), &called.receiver)
            && !self.listed.contains(&node.id())
            && self.is_walked(node, self.syntax.text(name))
        {
            let items = self.outside_items(node, value.clone())?;
            let receiver = self.syntax.plain(receiver).id();
            let before = self.clone();
            let link = self.given.insert(receiver, items);
            self.listed.push(node.id());
            let answer = self.call_here(node, form);
            self.listed.pop();
            match link {
                Some(link) => self.given.insert(receiver, link),
                None => self.given.remove(&receiver),
            };
            match answer {
                Ok(answer) => return Ok(Some(answer)),
                Err(_) => self.back_to(before),
            }
        }
        let mut stops = called.stops;
        let mut whole = called.whole;
        let closures = arguments
            .iter()
            .any(|argument| self.is_closure(*argument) && self.callable(*argument).is_none());
        let text = self.syntax.text(node);
        if closures || text.contains("::<") || !self.generics.is_empty() {
            whole = self.here(node, &whole);
        }
        let mut values: Vec<Value> = called.receiver.into_iter().collect();
        for argument in arguments {
            let lent = self
                .syntax
                .form(argument)
                .filter(|form| form.kind == "lent");
            let inner = lent.and_then(|form| form.part("value"));
            if self.is_closure(argument) && self.callable(argument).is_none() {
                values.extend(self.captured(argument)?);
                stops |= !never_stops(self.syntax, self.syntax.plain(argument));
                continue;
            }
            let value = self.value(inner.unwrap_or(argument))?;
            let head = self.types.head(&value.ty);
            let lent = inner.is_some() || self.points(argument) || self.can_write(argument);
            if lent && !matches!(head, Type::Outside(_)) || self.reads_lent_field(argument)? {
                return Err(refusal(
                    argument,
                    "code outside the file can change this value",
                ));
            }
            values.push(value);
        }
        let answer = self.asked(node, whole, &values, called.gives, stops)?;
        if self.syntax.is_awaited(node) {
            self.awaited.push(node.id());
        }
        Ok(Some(answer))
    }

    fn captured(&self, closure: Node<'t>) -> Outcome<Vec<Value>> {
        let known = |word: &str| self.frame.scope.iter().any(|held| held.name == word);
        let strange = Writers::strangers(self.syntax, closure, known);
        let changes = self.changes_around(closure) && !self.calls_outside(closure);
        let body = self.syntax.form(self.syntax.plain(closure));
        let body = body.and_then(|form| form.part("body"));
        let writes = body.is_some_and(|body| self.changed_inside(closure, body).is_err());
        if strange || changes || writes || self.can_write(closure) {
            return Err(refusal(
                closure,
                "formal cannot tell when code outside the file calls this function",
            ));
        }
        let text = self.syntax.text(closure);
        let words: HashSet<&str> = text
            .split(|letter: char| !letter.is_alphanumeric() && letter != '_')
            .collect();
        let mut seen = HashSet::new();
        let mut values = Vec::new();
        for held in self.frame.scope.iter().rev() {
            if held.name == COUNT || !words.contains(held.name) || !seen.insert(held.name) {
                continue;
            }
            if matches!(self.types.head(&held.ty), Type::Function(_)) {
                return Err(refusal(
                    closure,
                    "formal cannot tell when code outside the file calls this function",
                ));
            }
            values.push(Value {
                text: held.text.clone(),
                ty: held.ty.clone(),
            });
        }
        Ok(values)
    }

    fn explained(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Value>> {
        let words = ["context", "with_context", "wrap_err", "wrap_err_with"];
        let (Some(name), Some(receiver), Some(arguments)) = (
            form.part("name"),
            form.part("receiver"),
            form.part("arguments"),
        ) else {
            return Ok(None);
        };
        let word = self.syntax.text(name);
        if !words.contains(&word) || !self.syntax.named("function", word).is_empty() {
            return Ok(None);
        }
        let value = self.value(receiver)?;
        let value = self.fixed(&value);
        let held = &value.text;
        let (good, kept, missing) = match self.types.head(&value.ty) {
            Type::Result(good, _) => (
                good,
                format!("(Option.getD (Lang.good {held}) default)"),
                format!("(Lang.isBad {held})"),
            ),
            Type::Option(good) => (
                good,
                format!("(Option.getD {held} default)"),
                format!("(Option.isNone {held})"),
            ),
            _ => return Ok(None),
        };
        let bad = match self.types.head(&self.frame.result.clone()) {
            Type::Result(_, bad) if matches!(self.types.head(&bad), Type::Outside(_)) => *bad,
            _ => self.foreign_type("anyhow::Error"),
        };
        let mut given = self.captured(arguments)?;
        if let Type::Result(_, cause) = self.types.head(&value.ty) {
            given.push(Value {
                text: format!("(Option.getD (Lang.bad {held}) default)"),
                ty: *cause,
            });
        }
        let whole = self.here(node, word);
        let why = self.asked(node, whole, &given, Some(bad.clone()), false)?;
        Ok(Some(Value {
            text: format!(
                "(if {missing} then (Lang.Result.error {}) else (Lang.Result.ok {kept}))",
                why.text
            ),
            ty: Type::Result(good, Box::new(bad)),
        }))
    }

    fn can_write(&self, node: Node<'t>) -> bool {
        let mut function = node;
        while function.kind() != "function_item" {
            let Some(outer) = function.parent() else {
                return true;
            };
            function = outer;
        }
        Writers::of(self.syntax, function).carries(self.syntax, node)
    }

    fn asked(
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
        self.answers.push(Call {
            node,
            name: plain(&whole),
            whole,
            takes: values.iter().map(|value| value.ty.clone()).collect(),
            gives: gives.clone(),
            stops,
            changes: 0,
        });
        let texts: Vec<String> = values
            .iter()
            .map(|value| format!(" {}", value.text))
            .collect();
        let action = format!(
            "(⦃{}⦄ {}{})",
            self.answers.len() - 1,
            count.text,
            texts.concat()
        );
        let answer = if stops {
            self.bind(&action, gives)
        } else {
            let text = self.fresh();
            let ty = self.lean_type(&gives);
            self.line(format!("let {text} : {ty} := {action}"));
            Value { text, ty: gives }
        };
        self.line(format!("{COUNT} := {COUNT} + 1"));
        Ok(answer)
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

    fn unnamed_answer(&mut self, whole: &str, order: usize) -> Type {
        if whole.starts_with(NUMBER) {
            return self.foreign_type("f64");
        }
        let more = " part".repeat(order);
        self.foreign_type(&format!("{whole}(){more}"))
    }

    fn float_beside(&mut self, values: &[Value]) {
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

    fn outer_owner(&mut self, node: Node<'t>, value: &Value) -> Outcome<Option<String>> {
        if matches!(self.types.head(&value.ty), Type::Open(_)) {
            let Some(whole) = self.answered(&value.ty) else {
                return Ok(None);
            };
            let ty = self.unnamed_answer(&whole, 0);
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

    pub(super) fn outside_value(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        match node.kind() {
            "macro_invocation" => return self.outside_macro(node),
            "float_literal" => {
                let text = self.syntax.text(node);
                let ty = FLOATS.iter().find(|ty| text.ends_with(**ty));
                let ty = ty.map(|ty| self.foreign_type(ty));
                let whole = format!("{NUMBER}{text}");
                return self.asked(node, whole, &[], ty, false).map(Some);
            }
            "call_expression" => return self.outside_method(node),
            _ => {}
        }
        let Some(form) = self.syntax.form(node) else {
            return Ok(None);
        };
        match form.kind {
            "cast" | "negate" => {
                let Some(value) = form.part("value") else {
                    return Ok(None);
                };
                let value = self.value(value)?;
                let owner = self.outer_owner(node, &value)?;
                let (whole, ty) = match form.part("type") {
                    Some(ty) => (format!("as {}", self.syntax.text(ty)), self.ty(ty)?),
                    None => (
                        format!("{} neg", owner.as_deref().unwrap_or_default()),
                        value.ty.clone(),
                    ),
                };
                let outside = matches!(self.types.head(&ty), Type::Outside(_));
                if owner.is_none() && !outside {
                    return Ok(None);
                }
                let float = owner
                    .as_deref()
                    .is_some_and(|owner| FLOATS.contains(&owner));
                let stops = form.part("type").is_none() && !float;
                self.asked(node, whole, &[value], Some(ty), stops).map(Some)
            }
            "binary" => {
                let (Some(left), Some(right), Some(mark)) =
                    (form.part("left"), form.part("right"), form.part("operator"))
                else {
                    return Ok(None);
                };
                let Some((_, word)) = MARKS
                    .iter()
                    .find(|(held, _)| *held == self.syntax.text(mark))
                else {
                    return Ok(None);
                };
                let values = self.values(&[left, right])?;
                self.float_beside(&values);
                let mut owner = self.outer_owner(node, &values[0])?;
                if owner.is_none() {
                    owner = self.outer_owner(node, &values[1])?;
                }
                let Some(owner) = owner else {
                    return Ok(None);
                };
                let tests = ["eq", "ne", "lt", "le", "gt", "ge"].contains(word);
                let float = FLOATS.contains(&owner.as_str());
                let gives = if tests {
                    Some(Type::Bool)
                } else {
                    float.then(|| self.foreign_type(&owner))
                };
                let whole = format!("{owner}::{word}");
                self.asked(node, whole, &values, gives, !tests && !float)
                    .map(Some)
            }
            "get" | "part" => {
                let (Some(value), Some(name)) =
                    (form.part("value"), form.part("name").or(form.part("at")))
                else {
                    return Ok(None);
                };
                let value = self.value(value)?;
                let Some(owner) = self.outer_owner(node, &value)? else {
                    return Ok(None);
                };
                let whole = format!("{owner}.{}", self.syntax.text(name));
                self.asked(node, whole, &[value], None, false).map(Some)
            }
            "case" | "name" => {
                let text = self.syntax.text(node);
                let missing = text.contains("::") && self.is_missing(text);
                if self.find(text).is_some() || !missing && !self.is_outside(text) {
                    return Ok(None);
                }
                let whole = self.whole_path(text);
                self.asked(node, whole, &[], None, false).map(Some)
            }
            _ => Ok(None),
        }
    }

    pub(super) fn wraps(&mut self, result: &Type, bad: &Type) -> Option<Type> {
        let Type::Result(_, wanted) = self.types.head(result) else {
            return None;
        };
        let bad = self.types.head(bad);
        let wanted = self.types.head(&wanted);
        let outside = matches!(wanted, Type::Outside(_));
        (outside && !matches!(bad, Type::Open(_)) && bad != wanted).then_some(wanted)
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
        self.asked(node, format!("{owner}::from"), &[value], Some(ty), false)
    }

    fn here(&self, node: Node<'t>, whole: &str) -> String {
        let place = node.start_position();
        let function = self.open.last().map_or("", String::as_str);
        format!(
            "{whole}{WITH}the code of `{function}` at {}:{}",
            place.row + 1,
            place.column + 1
        )
    }

    pub(super) fn unknown_constants(&mut self, node: Node<'t>) -> Outcome<()> {
        for (name, width) in self.constants(node) {
            let whole = self.here(node, &format!("the constant `{name}`"));
            let value = self.asked(node, whole, &[], Some(Type::Int(width)), false)?;
            self.introduce(name, &value);
        }
        Ok(())
    }

    pub(super) fn outside_parts(
        &mut self,
        node: Node<'t>,
        pattern: Node<'t>,
        value: &Value,
    ) -> Outcome<()> {
        for name in Writers::names(self.syntax, pattern) {
            let whole = self.here(node, &format!("the part `{name}`"));
            let part = self.asked(node, whole, std::slice::from_ref(value), None, false)?;
            self.introduce(name, &part);
        }
        Ok(())
    }

    fn outside_macro(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        let name = node.child_by_field_name("macro");
        let name = name.map_or("", |name| self.syntax.text(name));
        let last = name.rsplit("::").next().unwrap_or(name);
        let text = without_literals(self.syntax, node);
        let leaves = ["?", "return", "break", "continue", "&mut", "_mut(", "await"];
        let Some((_, gives)) = MACROS
            .iter()
            .find(|(names, _)| names.contains(&last))
            .filter(|_| QUOTES.contains(&last) || !leaves.iter().any(|word| text.contains(word)))
        else {
            return Ok(None);
        };
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        let changed = function.and_then(|function| {
            Writers::of(self.syntax, function).changed(self.syntax, node, &self.frame.lent)
        });
        let referring = function.is_some_and(|held| !self.referring(node, held).is_empty());
        if referring || changed.is_none_or(|changed| !changed.is_empty()) {
            return Ok(None);
        }
        let gives = match *gives {
            "text" => Some(Type::Text(self.units())),
            "bytes" => Some(Type::List(Box::new(Type::Int("u8")))),
            "truth" => Some(Type::Bool),
            "number" => Some(Type::Int("u32")),
            "nothing" => Some(Type::Unit),
            "value" => Some(self.foreign_type("serde_json::Value")),
            _ => None,
        };
        let values = self.captured(node)?;
        let whole = self.here(node, &format!("{name}!"));
        self.asked(node, whole, &values, gives, false).map(Some)
    }

    fn outside_method(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        let Some(function) = node.child_by_field_name("function") else {
            return Ok(None);
        };
        let (Some(receiver), Some(name), Some(arguments)) = (
            function.child_by_field_name("value"),
            function.child_by_field_name("field"),
            node.child_by_field_name("arguments"),
        ) else {
            return Ok(None);
        };
        let value = self.value(receiver)?;
        let Some(owner) = self.outer_owner(node, &value)? else {
            return Ok(None);
        };
        let name = self.syntax.text(name);
        let own = !self.syntax.named("function", name).is_empty();
        let mut values = vec![value];
        for argument in Syntax::children(arguments) {
            if self.is_closure(argument) || self.can_write(argument) {
                return Ok(None);
            }
            values.push(self.value(argument)?);
        }
        let stops = own || STOPS.contains(&name);
        let whole = self.here(node, &format!("{owner}::{name}"));
        self.asked(node, whole, &values, None, stops).map(Some)
    }

    pub(super) fn outside_step(&mut self, node: Node<'t>) -> Outcome<bool> {
        if !matches!(
            node.kind(),
            "assignment_expression" | "compound_assignment_expr"
        ) {
            return self.outside_value(node).map(|found| found.is_some());
        }
        let left = node.child_by_field_name("left");
        let right = node.child_by_field_name("right");
        let (Some(left), Some(right)) = (left, right) else {
            return Ok(false);
        };
        let base = match left.kind() {
            "field_expression" => left.child_by_field_name("value"),
            "index_expression" | "unary_expression" => left.named_child(0),
            _ => None,
        };
        let Some(base) = base else {
            return Ok(false);
        };
        let base = self.value(base)?;
        if self.outer_owner(node, &base)?.is_none() || self.can_write(right) {
            return Ok(false);
        }
        self.value(right)?;
        Ok(true)
    }

    /// Whether the code walks what a lazy call on an unknown value gives. When it does not, that
    /// value can be another thing than a list, such as an outcome.
    fn is_walked(&self, node: Node<'t>, name: &str) -> bool {
        if ![
            "map",
            "filter",
            "filter_map",
            "and_then",
            "flat_map",
            "inspect",
        ]
        .contains(&name)
        {
            return true;
        }
        let Some(above) = node.parent() else {
            return false;
        };
        match above.kind() {
            "field_expression" => above
                .child_by_field_name("field")
                .is_some_and(|field| self.knows(&format!("list.{}", self.syntax.text(field)))),
            kind => matches!(kind, "for_expression" | "let_declaration"),
        }
    }

    pub(super) fn outside_items(&mut self, node: Node<'t>, list: Value) -> Outcome<Value> {
        let known = !matches!(self.types.head(&list.ty), Type::Open(_) | Type::Outside(_));
        if !self.reach.open || known {
            return Ok(list);
        }
        let Some(owner) = self.outer_owner(node, &list)? else {
            return Ok(list);
        };
        let gives = Type::List(Box::new(self.types.open()));
        self.asked(
            node,
            format!("{owner} in turn"),
            &[list],
            Some(gives),
            false,
        )
    }

    pub(super) fn outside_pattern(
        &mut self,
        node: Node<'t>,
        subject: &Value,
        found: &mut Found<'t>,
    ) -> Outcome<Option<String>> {
        let Some(form) = self.syntax.form(node) else {
            return Ok(None);
        };
        if !matches!(form.kind, "shape" | "case" | "name") {
            return Ok(None);
        }
        let text = self.syntax.text(node);
        let path = text.find(['(', '{', ' ']).map_or(text, |at| &text[..at]);
        let last = path.rsplit("::").next().unwrap_or(path);
        if !last.starts_with(char::is_uppercase) || self.outer_owner(node, subject)?.is_none() {
            return Ok(None);
        }
        let whole = self.whole_path(path);
        let mut names = Vec::new();
        self.leaves(node, &mut names);
        names.retain(|name| !path.split("::").any(|word| word == *name));
        for name in names {
            let held = self.asked(
                node,
                format!("{whole} holds {name}"),
                std::slice::from_ref(subject),
                None,
                false,
            )?;
            found.push((name, held));
        }
        let answer = self.asked(
            node,
            format!("{whole} matches"),
            std::slice::from_ref(subject),
            Some(Type::Bool),
            false,
        )?;
        Ok(Some(answer.text))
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
        self.asked(node, format!("{whole} call"), &values, gives, false)
    }

    fn type_named(&self, text: &str) -> Option<Type> {
        let word = text
            .trim()
            .trim_start_matches('&')
            .trim_end_matches(';')
            .trim();
        Some(match word {
            "str" | "String" => Type::Text(self.units()),
            "char" => Type::Char,
            "bool" => Type::Bool,
            "()" => Type::Unit,
            _ => Type::Int(width_of(word)?.name),
        })
    }

    fn promised_by(&self, owner: &str, name: &str) -> Option<Type> {
        let held = owner.strip_prefix("dyn ")?;
        let held = held.split('+').next()?.trim();
        let [own] = self.look(&["unlike"], held)[..] else {
            return None;
        };
        let text = self.syntax.text(own);
        let at = text.find(&format!("fn {name}("))?;
        let signature = &text[at..];
        let signature = &signature[..signature.find([';', '{'])?];
        match signature.split_once("->") {
            Some((_, gives)) => self.type_named(gives),
            None => Some(Type::Unit),
        }
    }

    pub(super) fn stands_outside(&mut self, whole: &str) -> Option<Type> {
        if !self.reach.open {
            return None;
        }
        let ty = self.foreign_type(whole);
        if let Type::Outside(name) = &ty {
            self.unsized_ones.push(name.to_string());
        }
        Some(ty)
    }

    pub(super) fn goes_away(&mut self, node: Node<'t>) -> Outcome<bool> {
        let form = self.syntax.form(node);
        let lent = form.is_some_and(|form| form.kind == "lent");
        Ok(lent
            || self.points(node)
            || self.can_write(node)
            || self.is_closure(node)
            || self.reads_lent_field(node)?)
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
        let owner = self.outer_owner(node, &made)?.unwrap_or_default();
        let whole = format!("{owner} from");
        self.asked(node, whole, &[value], Some(wanted), false)
    }

    pub(super) fn fill_type(&mut self, ty: &Type, name: &str) {
        if !self.reach.open {
            return;
        }
        let mut left = Vec::new();
        self.types.unknowns(ty, &mut left);
        left.retain(|ty| !self.types.is_number(ty));
        for (at, part) in left.iter().enumerate() {
            let held = self.foreign_type(&format!("{name}{WITH}{UNKNOWN_TYPE} {at}"));
            self.types.unify(part, &held);
        }
    }

    fn is_final(&self, node: Node<'t>) -> bool {
        self.calling.len() == 1 && self.is_last(node)
    }

    /// Whether the function answers with `node` and does nothing after it.
    pub(super) fn is_last(&self, node: Node<'t>) -> bool {
        let mut below = node;
        while let Some(above) = below.parent() {
            let mut cursor = above.walk();
            let is_last = above.named_children(&mut cursor).last() == Some(below);
            match above.kind() {
                "return_expression" | "function_item" => return !self.calls_itself(above),
                "expression_statement" if !self.syntax.text(above).ends_with(';') => {}
                "block" | "if_expression" | "match_arm" if is_last => {}
                "if_expression" if above.child_by_field_name("consequence") == Some(below) => {}
                "else_clause" | "match_block" | "parenthesized_expression" | "unsafe_block" => {}
                "match_expression" if above.child_by_field_name("body") == Some(below) => {}
                _ => return false,
            }
            below = above;
        }
        false
    }

    fn calls_itself(&self, node: Node<'t>) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let Some(function) = around.find(|node| node.kind() == "function_item") else {
            return true;
        };
        let part = |name: &str| function.child_by_field_name(name);
        let (Some(name), Some(body)) = (part("name"), part("body")) else {
            return true;
        };
        self.names(body, self.syntax.text(name))
    }

    fn names(&self, node: Node<'t>, name: &str) -> bool {
        if matches!(
            node.kind(),
            "identifier" | "field_identifier" | "token_tree"
        ) {
            let prefix = node
                .parent()
                .and_then(|above| above.child_by_field_name("path"));
            let words = self.syntax.text(node);
            let mut words = words.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
            return prefix != Some(node) && words.any(|word| word == name);
        }
        let mut cursor = node.walk();
        node.named_children(&mut cursor)
            .any(|child| self.names(child, name))
    }

    fn blame_around(&mut self, node: Node<'t>, why: &Refusal) {
        let mut above = node.parent();
        while let Some(held) = above {
            let known = self.reach.blanks.borrow().contains_key(&held.id());
            if held.kind() == "function_item" {
                return;
            }
            if !known && (held.kind().contains("expression") || held.kind() == "let_declaration") {
                self.blamed = Some((held.id(), why.clone()));
                return;
            }
            above = held.parent();
        }
    }

    pub(super) fn settle_answers(&mut self, from: usize) -> Outcome<()> {
        for at in from..self.answers.len() {
            let gives = self.answers[at].gives.clone();
            let mut left = Vec::new();
            self.types.unknowns(&gives, &mut left);
            left.retain(|ty| !self.types.is_number(ty));
            for (order, part) in left.iter().enumerate() {
                let whole = self.answers[at].whole.clone();
                let ty = self.unnamed_answer(&whole, order);
                self.types.unify(part, &ty);
            }
            if !self.is_settled(&gives) {
                let node = self.answers[at].node;
                let why = refusal(
                    node,
                    "formal cannot tell the type of the answer of code outside the file",
                );
                self.blame_around(node, &why);
                return Err(why);
            }
        }
        Ok(())
    }

    fn is_function_here(&self, name: &str) -> bool {
        let ends = name.match_indices('_').map(|(at, _)| at + 1);
        std::iter::once(0).chain(ends).any(|at| {
            let functions = self.syntax.named("function", &name[at..]);
            let mut functions = functions.into_iter();
            functions.any(|node| self.whole(node, &name[at..]).replace('.', "_") == name)
        })
    }

    pub(super) fn name_answers(
        &mut self,
        from: usize,
        lines: &mut [(usize, String)],
    ) -> Outcome<()> {
        for (at, call) in self.answers.split_off(from).into_iter().enumerate() {
            let settled = |ty: &Type| {
                self.types
                    .settled(ty, self.integer)
                    .ok_or_else(|| refusal(call.node, "formal cannot tell the type of each value"))
            };
            let gives = settled(&call.gives)?;
            let linked = gives.can_link(call.changes)
                || gives.can_hold(call.changes) && self.is_lending(call.node);
            self.keeps |= linked;
            if linked && !self.is_final(call.node) {
                let why = refusal(
                    call.node,
                    "code that formal cannot translate can keep a reference to what it changes",
                );
                self.blame_around(call.node, &why);
                return Err(why);
            }
            let mut found = Foreign {
                whole: call.whole,
                name: escaped(&call.name),
                takes: call.takes.iter().map(settled).collect::<Outcome<_>>()?,
                gives,
                stops: call.stops,
            };
            if self.is_function_here(&found.name) {
                found.name.push('\'');
            }
            while self
                .foreigners
                .iter()
                .any(|held| held.name == found.name && *held != found)
                || self.outer_types.iter().any(|(name, _)| *name == found.name)
            {
                found.name.push('\'');
            }
            let mark = format!("⦃{}⦄", from + at);
            for (_, line) in &mut *lines {
                *line = line.replace(&mark, &found.name);
            }
            if !self.foreigners.contains(&found) {
                self.foreigners.push(found);
            }
        }
        Ok(())
    }
}

struct Called {
    whole: String,
    receiver: Option<Value>,
    gives: Option<Type>,
    stops: bool,
}
