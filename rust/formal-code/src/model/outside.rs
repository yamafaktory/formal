//! Types and functions that no file of the model holds: a type without a meaning, and answers that
//! nothing is known about. A running number tells one call from every other one.

use std::{
    cell::{
        Cell,
        RefCell,
    },
    collections::{
        BTreeSet,
        HashMap,
        HashSet,
    },
    rc::Rc,
};

use tree_sitter::Node;

use super::{
    Refusal,
    asked::{
        FLOATS,
        NUMBER,
    },
    blanks::without_marks,
    loose::{
        Covered,
        Loose,
    },
    passed::Kept,
    patterns::Found,
    rest::Rest,
    shared::{
        Writers,
        is_plain_type,
        never_stops,
        without_literals,
    },
    strangers::UNSIZED,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Held,
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        width_of,
    },
};

pub(super) const COUNT: &str = "outside'";
/// The type of `COUNT`. It is `Int` in a model that takes no lock to write.
pub(super) const STATE: &str = "Outside'";

/// The calls that no type of the library stops on.
const QUIET: [&str; 12] = [
    "as_bytes", "as_ref", "as_slice", "as_str", "is_empty", "is_err", "is_none", "is_ok",
    "is_some", "len", "ok", "err",
];

const MARKS: [(&str, &str); 16] = [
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
    ("&", "bitand"),
    ("|", "bitor"),
    ("^", "bitxor"),
    ("<<", "shl"),
    (">>", "shr"),
];

pub(super) const WITH: &str = " with ";
const QUOTES: [&str; 4] = [
    "parse_quote",
    "parse_quote_spanned",
    "quote",
    "quote_spanned",
];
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
    (
        &[
            "Token",
            "anyhow",
            "eyre",
            "format_ident",
            "ns_string",
            "option_env",
        ],
        "unknown",
    ),
    (&QUOTES, "unknown"),
];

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
    /// Why the asked function itself is one unknown part.
    pub(super) gap: Option<Refusal>,
    /// Whether the rest of the asked function can become one unknown part.
    pub(super) cuts: bool,
    pub(super) callers: Rc<RefCell<HashSet<usize>>>,
    /// Each function and closure that formal read as one that does not count, in the order it did.
    pub(super) uncounted: Rc<RefCell<Vec<usize>>>,
    pub(super) blanks: Rc<RefCell<HashMap<usize, Refusal>>>,
    pub(super) hopeless: Rc<RefCell<HashSet<usize>>>,
    /// How many unknown parts became a smaller one.
    pub(super) parted: Rc<Cell<usize>>,
    pub(super) written: Rc<RefCell<HashSet<(usize, String)>>>,
    pub(super) handles: Rc<RefCell<HashMap<usize, String>>>,
    pub(super) dropped: Rc<RefCell<Option<Refusal>>>,
    /// The types that share their name with another one of the model, with the place of each.
    pub(super) twins: Rc<RefCell<BTreeSet<(String, usize)>>>,
    /// The types whose own `drop` runs before a function returns, with the function.
    pub(super) endings: Rc<RefCell<BTreeSet<(usize, String)>>>,
    /// The variables that unknown code can still change after its call.
    pub(super) loose: Rc<RefCell<BTreeSet<Loose>>>,
    /// The parts that formal left unknown, by place. A smaller unknown part inside is gone.
    pub(super) covered: Rc<RefCell<BTreeSet<Covered>>>,
    /// Those that the last run needed.
    pub(super) needed: Rc<RefCell<BTreeSet<Loose>>>,
    /// The variables that a call changes through a reference that unknown code gave.
    pub(super) returned: Rc<RefCell<HashSet<(usize, String)>>>,
    /// The statement of the asked function that formal reads.
    pub(super) at: Rc<Cell<usize>>,
    pub(super) rest: Rc<RefCell<Option<Rest>>>,
    /// The calls whose answer meets a number, while nothing tells which type of number it is.
    pub(super) unnumbered: Rc<RefCell<HashSet<usize>>>,
    /// The outside types that later code gives to unknown answers, by the text that names each answer.
    pub(super) learnt: Rc<RefCell<HashMap<String, String>>>,
    /// The types whose values a model puts in order, or holds as keys.
    pub(super) keyed: Rc<RefCell<BTreeSet<String>>>,
    /// The numbers in the code whose type only code outside the file decides.
    pub(super) unsized_numbers: Rc<RefCell<HashSet<usize>>>,
    /// The places that need a default value of a type from outside the file.
    pub(super) defaults: Rc<RefCell<HashSet<usize>>>,
    /// The calls whose answer formal cannot follow to a place.
    pub(super) unlent: Rc<RefCell<HashSet<usize>>>,
    /// The calls such as `get_mut` on a value that no file here holds.
    pub(super) apart: Rc<RefCell<HashSet<usize>>>,
    /// The names of the functions that hold `unsafe` code.
    pub(super) risky: Rc<HashSet<String>>,
    /// The code that each unknown part stands for, by the name of the part.
    pub(super) sources: Rc<RefCell<HashMap<String, String>>>,
}

impl Reach {
    /// The same question, with nothing learnt yet.
    pub(super) fn afresh(&self) -> Self {
        Self {
            open: self.open,
            gap: self.gap.clone(),
            cuts: self.cuts,
            ..Self::default()
        }
    }

    pub(super) fn stands_for(&self, whole: &str, code: &str) {
        let mut sources = self.sources.borrow_mut();
        sources.insert(whole.to_string(), code.to_string());
    }

    pub(super) fn size(&self) -> usize {
        self.callers.borrow().len()
            + self.blanks.borrow().len()
            + self.hopeless.borrow().len()
            + self.parted.get()
            + self.written.borrow().len()
            + self.handles.borrow().len()
            + self.endings.borrow().len()
            + self.unnumbered.borrow().len()
            + self.unsized_numbers.borrow().len()
            + self.learnt.borrow().len()
            + self.apart.borrow().len()
            + self.unlent.borrow().len()
            + self.defaults.borrow().len()
            + self.loose.borrow().len()
            + self.returned.borrow().len()
    }
}

fn plain_words(text: &str) -> impl Iterator<Item = &str> {
    let words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
    words.filter(|word| word.starts_with(|letter: char| letter.is_alphabetic() || letter == '_'))
}

impl<'t> Translator<'_, 't> {
    pub(super) fn needs_count(&self, function: Node<'t>) -> bool {
        let counts = self.reach.callers.borrow().contains(&function.id());
        if !counts {
            self.reach.uncounted.borrow_mut().push(function.id());
        }
        counts
    }

    /// Whether the code around was read as if a function did not count, and formal learnt since that
    /// it does. `before` says how much of that code came before the function that failed. While
    /// this is false, only that function needs another try.
    pub(super) fn is_stale(&self, before: usize) -> bool {
        let callers = self.reach.callers.borrow();
        let uncounted = self.reach.uncounted.borrow();
        uncounted[..before]
            .iter()
            .any(|held| callers.contains(held))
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
                    reads: Vec::new(),
                    whole: format!("{owner}::{text}"),
                    receiver: None,
                    stops: true,
                }));
            }
            if form.part("trait").is_some() {
                return Ok(None);
            }
            let outside = self.is_outside(&whole) || self.is_added_to_number(&whole);
            let missing = !outside && self.is_missing(path) && self.is_missing(&whole);
            if missing || outside {
                return Ok(Some(self.called_by_path(&whole)));
            }
            let owner = self.own_named(path);
            return Ok(owner.and_then(|owner| self.made_for(&owner, text)));
        }
        let Some(receiver) = form.part("receiver") else {
            if let Some(held) = self.find(text) {
                let owner = self.outer_owner(node, &held)?;
                return Ok(owner.map(|owner| Called {
                    whole: format!("{owner} call"),
                    receiver: Some(held),
                    gives: None,
                    stops: true,
                    reads: Vec::new(),
                }));
            }
            let free = self.find(text).is_none() && !self.frame.locals.contains(&text);
            let outside = free && (self.is_outside(text) || self.is_added_to_number(text));
            let missing = free && !outside && self.is_missing(text);
            return Ok((missing || outside).then(|| self.called_by_path(text)));
        };
        let value = self.value(receiver)?;
        if let Type::Shape(shape) = self.types.head(&value.ty)
            && self.declares(&shape.name)
            && let Some(called) = self.made_for(&shape.name, text)
        {
            return Ok(Some(called));
        }
        let Some(whole) = self.outer_owner(node, &value)? else {
            let gives = self.format_flag(receiver, &value, text);
            if gives.is_some() {
                self.apart.borrow_mut().insert(node.id());
                self.plain.borrow_mut().insert(node.id());
            }
            return Ok(match gives {
                Some(gives) => Some(Called {
                    whole: format!("fmt::Formatter::{text}"),
                    receiver: Some(value),
                    gives: Some(gives),
                    reads: Vec::new(),
                    stops: false,
                }),
                None => self.added_method(receiver, value, text),
            });
        };
        let bare = whole.strip_prefix(UNSIZED).unwrap_or(&whole);
        let last = bare.rsplit("::").next().unwrap_or(bare).trim();
        let own = !self.syntax.named("unlike", last).is_empty()
            || bare == whole && !self.syntax.named("function", text).is_empty();
        if self.answers_plainly(&whole, text) {
            self.plain.borrow_mut().insert(node.id());
        }
        Ok(Some(Called {
            gives: match self.promised_by(&whole, text) {
                Some(gives) => Some(gives),
                None => match self.taken_lock(&whole, text) {
                    Some(gives) => Some(gives),
                    None => self.standard_answer(&whole, text),
                },
            },
            stops: own || !QUIET.contains(&text) && !FLOATS.contains(&whole.as_str()),
            reads: {
                let wanted = self.wanted_by(&whole, text).into_iter();
                let plain = wanted.map(|text| Some(text).filter(|text| is_plain_type(text)));
                plain.map(|text| self.type_named(text?)).collect()
            },
            whole: format!("{whole}::{text}"),
            receiver: Some(value),
        }))
    }

    /// The name of the type that the files here declare as `path`.
    pub(super) fn own_named(&self, path: &str) -> Option<String> {
        if self.language.setting("self") == Some(path) {
            return self.types.name(self.frame.owner.as_ref()?);
        }
        let base = path.split('<').next()?.trim_end_matches("::");
        let found = self.look(&["record", "choice"], base);
        let [only] = found.as_slice() else {
            return None;
        };
        let name = self.syntax.form(*only)?.part("name")?;
        Some(self.syntax.text(name).to_string())
    }

    /// The function `name` that no file here writes for its type `owner`.
    fn made_for(&self, owner: &str, name: &str) -> Option<Called> {
        self.is_unwritten(owner, name).then(|| Called {
            whole: format!("{owner}::{name}"),
            receiver: None,
            gives: None,
            stops: true,
            reads: Vec::new(),
        })
    }

    /// Whether no file here writes the function `name` for the type `owner`. A macro makes it then,
    /// or another type that `owner` stands for holds it.
    pub(super) fn is_unwritten(&self, owner: &str, name: &str) -> bool {
        let written = self.syntax.named("function", name);
        let apart = |function: &Node<'t>| {
            let held = self.owner(*function).map(|held| self.syntax.text(held));
            let held = held.and_then(|held| held.split('<').next()?.rsplit("::").next());
            held.is_some_and(|held| held != owner)
                && self.default_of(*function).is_none()
                && !self.is_blanket(*function)
        };
        self.syntax.has_modules()
            && name.starts_with(|first: char| first.is_lowercase() || first == '_')
            && written.iter().all(apart)
            && !self.unread_impl(Some(owner), name)
    }

    /// Whether `path` names a function that a trait outside the file gives to a number type.
    fn is_added_to_number(&self, path: &str) -> bool {
        let Some((owner, name)) = path.split_once("::") else {
            return false;
        };
        let number = width_of(owner).is_some() || FLOATS.contains(&owner);
        let keys = [
            format!("{owner}::{name}"),
            format!("{owner}.{name}"),
            format!("integer.{name}"),
        ];
        let word = |letter: char| letter.is_alphanumeric() || letter == '_';
        number
            && name.chars().all(word)
            && !keys.iter().any(|key| self.knows(key))
            && self.syntax.named("function", name).is_empty()
    }

    fn called_by_path(&mut self, path: &str) -> Called {
        let whole = self.whole_path(path);
        Called {
            gives: self
                .standard_function(&whole)
                .or_else(|| self.type_of_case(path)),
            whole,
            receiver: None,
            reads: Vec::new(),
            stops: true,
        }
    }

    fn added_method(&self, receiver: Node<'t>, value: Value, name: &str) -> Option<Called> {
        let tuple = matches!(self.types.head(&value.ty), Type::Tuple(_));
        let kind = self.kind_of(&value).or(tuple.then_some("tuple"))?;
        let root = self.root(receiver);
        let held =
            root.and_then(|root| self.frame.scope.iter().rev().find(|held| held.name == root));
        let still = name == "into" || held.map_or(root.is_none(), |held| held.fixed);
        let known = self.knows(&format!("{kind}.{name}"))
            || self
                .syntax
                .language
                .changing
                .keys()
                .any(|key| key.rsplit('.').next() == Some(name));
        let own = !self.syntax.named("function", name).is_empty();
        let apart = !self.points(receiver) && !self.can_write(receiver);
        let reads = still && apart;
        let lends = held.is_some() && !matches!(self.types.head(&value.ty), Type::Open(_));
        (!known && !own && (reads || lends)).then(|| Called {
            whole: format!("{kind}::{name}"),
            receiver: reads.then_some(value),
            gives: None,
            reads: Vec::new(),
            stops: !QUIET.contains(&name),
        })
    }

    /// Whether `node` is a variable that the call takes over. The function does not see what the call
    /// changes in it, unless the value holds a reference to another variable.
    fn is_given_away(&self, node: Node<'t>, ty: &Type) -> bool {
        let name = self.syntax.text(node);
        let held = self.find_name(name).and_then(|name| self.find(name));
        matches!(ty, Type::Shape(_))
            && held.is_some()
            && self.changeable(node, name).is_err()
            && !self.frame.lent.contains(&name)
            && !self.is_pointer(name)
            && !holds_lent(ty)
    }

    /// Whether a method can change `receiver` in place.
    fn is_changeable(&self, receiver: Node<'t>) -> bool {
        let root = self.root(receiver);
        let mut scope = self.frame.scope.iter().rev();
        let held = root.and_then(|root| scope.find(|held| held.name == root));
        held.is_some_and(|held| !held.fixed)
    }

    /// The answer of a call that formal knows, or of a function that the code got as a value.
    fn known_call(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Option<Value>> {
        if form.part("type").is_none()
            && form.part("receiver").is_none()
            && let Some(name) = form.part("name")
            && let Some(function) = self.callable(name)
        {
            let values = form.part("arguments");
            let values = self.values(&values.map_or_else(Vec::new, Syntax::children))?;
            return self.call_unknown(node, function, values).map(Some);
        }
        self.explained(node, form)
    }

    /// The outside function that the call `node` names, unless it leaves the program.
    fn outside_target(&mut self, node: Node<'t>, form: &Form<'t>) -> Option<Called> {
        let called = self.outside_whole(node, form).ok().flatten()?;
        let last = called.whole.rsplit("::").next().unwrap_or_default();
        (!LEAVES.contains(&last)).then_some(called)
    }

    pub(super) fn outside_call(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
    ) -> Outcome<Option<Value>> {
        if let Some(value) = self.known_call(node, form)? {
            return Ok(Some(value));
        }
        let Some(called) = self.outside_target(node, form) else {
            return Ok(None);
        };
        if let Some(value) = self.let_go(node, form, &called.whole)? {
            return Ok(Some(value));
        }
        let arguments = form.part("arguments");
        let mut arguments = arguments.map_or_else(Vec::new, Syntax::children);
        let own = form
            .part("receiver")
            .filter(|_| called.receiver.is_none() && called.whole.contains("::"));
        if let Some(own) = own {
            arguments.insert(0, own);
        }
        if let Some(answer) = self.items_of(node, form, &called, &arguments)? {
            return Ok(Some(answer));
        }
        let mut stops = called.stops;
        let mut whole = called.whole;
        let closures = arguments
            .iter()
            .any(|argument| self.is_closure(*argument) && self.callable(*argument).is_none());
        let text = self.syntax.text(node);
        let plain = whole.clone();
        if closures || text.contains("::<") || !self.generics.is_empty() {
            whole = self.here(node, &whole);
        }
        let mut values: Vec<Value> = called.receiver.into_iter().collect();
        let (mut places, mut changing, mut back) = (Vec::new(), None, None);
        for (at, argument) in arguments.into_iter().enumerate() {
            let reads = called.reads.get(at).cloned().flatten();
            let lent = self
                .syntax
                .form(argument)
                .filter(|form| form.kind == "lent");
            let inner = lent.and_then(|form| form.part("value"));
            if self.is_closure(argument) && self.callable(argument).is_none() {
                match self.captured(argument) {
                    Ok(captured) => values.extend(captured),
                    Err(why) if back.is_none() => back = Some((argument, why)),
                    Err(why) => return Err(why),
                }
                stops |= !never_stops(self.syntax, self.syntax.plain(argument));
                continue;
            }
            let before = inner.map(|_| self.clone());
            let mut value = self.value(inner.unwrap_or(argument))?;
            let head = self.types.head(&value.ty);
            if let (Type::Open(_), Some(ty)) = (&head, &reads) {
                self.types.unify(&value.ty, ty);
            }
            let lent = reads.is_none()
                && !self.is_given_away(argument, &head)
                && (inner.is_some()
                    || self.points(argument)
                    || self.can_write(argument)
                    || own == Some(argument) && self.is_changeable(argument));
            if lent && !matches!(head, Type::Outside(_)) || self.reads_lent_field(argument)? {
                let why = refusal(argument, "code outside the file can change this value");
                if !lent || self.reads_lent_field(argument)? {
                    return Err(why);
                }
                if let Some(before) = before {
                    self.back_to(before);
                }
                let place = self.lent_place(inner.unwrap_or(argument), &why)?;
                value.clone_from(&place.value);
                places.push((self.syntax.text(inner.unwrap_or(argument)), place));
                changing = Some(why);
            }
            values.push(value);
        }
        let lone = changing.is_none() && back.is_none();
        let answer = match (changing, back) {
            (Some(_), Some((_, why))) => return Err(why),
            (None, Some((closure, why))) => {
                let closure = self.syntax.plain(closure);
                self.called_back(node, closure, whole, &values, called.gives, &why)?
            }
            (Some(why), None) => {
                self.asked_lending(node, whole, &values, called.gives, &places, &why)?
            }
            (None, None) => self.asked(node, whole, &values, called.gives, stops)?,
        };
        let taken = if lone { values.as_slice() } else { &[] };
        if !self.records_lock(node, &plain, taken, &answer) {
            self.owns(node, &answer.ty);
        }
        if self.syntax.is_awaited(node) {
            self.awaited.push(node.id());
        }
        Ok(Some(answer))
    }

    /// The answer of a method of a list that formal knows, on the items of a value that no file here
    /// holds.
    fn items_of(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        called: &Called,
        arguments: &[Node<'t>],
    ) -> Outcome<Option<Value>> {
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
        Ok(None)
    }

    /// What the closure `kept` captures, when it changes nothing and each name it uses still means
    /// here what it meant where the code wrote it.
    fn captured_unchanged(&self, kept: &Kept<'t>) -> Option<Vec<Value>> {
        if self.syntax.form(kept.node)?.kind != "closure" {
            return None;
        }
        if kept.is_passed {
            let read = |own: &mut Self| own.captured(kept.node).ok();
            return self.clone().at_home(kept.clone(), read);
        }
        let text = self.syntax.text(kept.node);
        let mut words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
        let same = words.all(|word| {
            let count = |scope: &[Held<'t>]| scope.iter().filter(|held| held.name == word).count();
            count(&kept.scope) == count(&self.frame.scope)
        });
        same.then(|| self.captured(kept.node).ok()).flatten()
    }

    fn captured(&self, closure: Node<'t>) -> Outcome<Vec<Value>> {
        let known = |word: &str| self.frame.scope.iter().any(|held| held.name == word);
        let strange = Writers::strangers(self.syntax, &[closure], known);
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
            if let Type::Function(at) = self.types.head(&held.ty) {
                let inner = self.closures[at].clone();
                let inner = self.captured_unchanged(&inner);
                values.extend(inner.ok_or_else(|| {
                    refusal(
                        closure,
                        "formal cannot tell when code outside the file calls this function",
                    )
                })?);
                continue;
            }
            values.push(Value {
                text: held.text.clone(),
                ty: held.ty.clone(),
            });
        }
        let mut seen = HashSet::new();
        values.retain(|value| seen.insert(value.text.clone()));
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
        let why = self.asked(node, whole, &given, Some(bad.clone()), true)?;
        Ok(Some(Value {
            text: format!(
                "(if {missing} then (Lang.Result.error {}) else (Lang.Result.ok {kept}))",
                why.text
            ),
            ty: Type::Result(good, Box::new(bad)),
        }))
    }

    pub(super) fn can_write(&self, node: Node<'t>) -> bool {
        let mut function = node;
        while function.kind() != "function_item" {
            let Some(outer) = function.parent() else {
                return true;
            };
            function = outer;
        }
        let mut names: Vec<&str> = self.frame.scope.iter().map(|held| held.name).collect();
        names.retain(|name| {
            let mut held = self.frame.scope.iter().filter(|held| held.name == *name);
            held.all(|held| matches!(self.types.head(&held.ty), Type::Outside(_)))
        });
        let plain = self.plain.borrow();
        let writers = Writers::without(self.syntax, function, &plain, &names);
        writers.can_reach(self.syntax, node)
    }

    pub(super) fn outside_value(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        match node.kind() {
            "macro_invocation" => return self.outside_macro(node),
            "float_literal" => return self.float(node, "").map(Some),
            "call_expression" => return self.outside_method(node),
            "integer_literal" if self.is_float(node) => return self.float(node, "").map(Some),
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
                let inner = value;
                let value = self.value(inner)?;
                let owner = self.outer_owner(node, &value)?;
                let (whole, ty) = match form.part("type") {
                    Some(ty) if self.syntax.text(ty) == "_" => {
                        ("as _".to_string(), self.types.open())
                    }
                    Some(ty) => (format!("as {}", self.syntax.text(ty)), self.ty(ty)?),
                    None => (
                        format!("{} neg", owner.as_deref().unwrap_or_default()),
                        value.ty.clone(),
                    ),
                };
                let outside = matches!(self.types.head(&ty), Type::Outside(_) | Type::Open(_));
                if owner.is_none() && !outside {
                    return Ok(None);
                }
                let pointer = whole.starts_with("as *");
                if owner.is_none() && pointer && (self.points(inner) || self.can_write(inner)) {
                    let why = refusal(node, "code outside the file can change this value");
                    let place = self.lent_place(inner, &why)?;
                    let lent = [(self.syntax.text(inner), place)];
                    let answer =
                        self.asked_lending(node, whole, &[value], Some(ty), &lent, &why)?;
                    return Ok(Some(answer));
                }
                let float = owner
                    .as_deref()
                    .is_some_and(|owner| FLOATS.contains(&owner));
                let stops = form.part("type").is_none() && !float;
                self.asked(node, whole, &[value], Some(ty), stops).map(Some)
            }
            "binary" => {
                let (Some(left), Some(right)) = (form.part("left"), form.part("right")) else {
                    return Ok(None);
                };
                let values = self.values(&[left, right])?;
                self.outside_operator(node, form, &values)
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
            "range" => {
                let ends = [form.part("from"), form.part("to")];
                let [from, to] = ends.map(|end| end.map_or("", |_| "_"));
                let last = form.setting("last").map_or("", |_| "=");
                let values = self.values(&ends.into_iter().flatten().collect::<Vec<_>>())?;
                let whole = format!("a range {from}..{last}{to}");
                self.asked(node, whole, &values, None, false).map(Some)
            }
            "bound" | "case" | "name" => {
                let text = self.syntax.text(node);
                if let Some(ty) = Self::constant_of_float(text) {
                    let ty = self.foreign_type(ty);
                    return self
                        .asked(node, text.to_string(), &[], Some(ty), false)
                        .map(Some);
                }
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

    /// What an index into `list` gives, when formal does not know the type of `list`. The method is
    /// `index`, or `index_mut` when the code can change the item.
    pub(super) fn outside_index(
        &mut self,
        node: Node<'t>,
        list: &Value,
        at: &Value,
        method: &str,
    ) -> Outcome<Option<Value>> {
        if !self.reach.open {
            return Ok(None);
        }
        let Some(owner) = self.outer_owner(node, list)? else {
            return Ok(None);
        };
        let whole = format!("{owner}::{method}");
        let values = [list.clone(), at.clone()];
        self.asked(node, whole, &values, None, true).map(Some)
    }

    /// The part between two ends of `whole`, when formal does not know the type of `whole`.
    pub(super) fn outside_slice(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        whole: &Value,
        ends: [Option<&Value>; 2],
    ) -> Outcome<Option<Value>> {
        if !self.reach.open {
            return Ok(None);
        }
        let Some(owner) = self.outer_owner(node, whole)? else {
            return Ok(None);
        };
        let [from, to] = ends.map(|end| end.map_or("", |_| "_"));
        let last = form.setting("last").map_or("", |_| "=");
        let name = format!("{owner}::index {from}..{last}{to}");
        let mut values = vec![whole.clone()];
        values.extend(ends.into_iter().flatten().cloned());
        self.asked(node, name, &values, None, true).map(Some)
    }

    pub(super) fn outside_operator(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        values: &[Value],
    ) -> Outcome<Option<Value>> {
        let mark = form.part("operator").map(|mark| self.syntax.text(mark));
        let Some((_, word)) = MARKS.iter().find(|(held, _)| Some(*held) == mark) else {
            return Ok(None);
        };
        self.float_beside(values);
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
        self.asked(node, whole, values, gives, !float).map(Some)
    }

    /// The value that `left` has after an operator of its own type changes it, when no file here
    /// holds that type.
    pub(super) fn outside_update(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        left: &Value,
        right: &Value,
    ) -> Outcome<Option<Value>> {
        let own =
            |ty: &Type| matches!(self.types.head(ty), Type::Open(_)) && !self.types.is_number(ty);
        if own(&left.ty) && self.reach.open {
            self.outer_owner(node, left)?;
        }
        if !self.reach.open || !matches!(self.types.head(&left.ty), Type::Outside(_)) {
            return Ok(None);
        }
        let (Some(mark), Some(value)) = (form.part("operator"), form.part("value")) else {
            return Ok(None);
        };
        let mark = self.syntax.text(mark).trim_end_matches('=');
        let Some((_, word)) = MARKS.iter().find(|(held, _)| *held == mark) else {
            return Ok(None);
        };
        if self.points(value) || self.can_write(value) {
            return Err(self.unknown(node));
        }
        let owner = self.outer_owner(node, left)?.unwrap_or_default();
        let float = FLOATS.contains(&owner.as_str());
        let whole = if float {
            format!("{owner}::{word}")
        } else {
            format!("{owner}::{word}_assign")
        };
        let values = [left.clone(), right.clone()];
        self.float_beside(&values);
        self.asked(node, whole, &values, Some(left.ty.clone()), !float)
            .map(Some)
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

    fn is_float(&self, node: Node<'t>) -> bool {
        let text = self.syntax.text(node);
        !text.starts_with("0x") && FLOATS.iter().any(|ty| text.ends_with(ty))
    }

    /// The type of a constant such as `f32::MAX` or `std::f64::consts::PI`.
    fn constant_of_float(path: &str) -> Option<&'static str> {
        let (home, name) = path.rsplit_once("::")?;
        let constant = name.chars().all(|letter| !letter.is_lowercase());
        let home = home
            .trim_start_matches("std::")
            .trim_start_matches("core::");
        let home = home.trim_end_matches("::consts");
        FLOATS.into_iter().find(|ty| constant && *ty == home)
    }

    pub(super) fn float(&mut self, node: Node<'t>, sign: &str) -> Outcome<Value> {
        let text = self.syntax.text(node);
        let ty = FLOATS.iter().find(|ty| text.ends_with(**ty));
        let ty = ty.map(|ty| self.foreign_type(ty));
        self.asked(node, format!("{NUMBER}{sign}{text}"), &[], ty, false)
    }

    fn outside_macro(&mut self, node: Node<'t>) -> Outcome<Option<Value>> {
        let name = node.child_by_field_name("macro");
        let name = name.map_or("", |name| self.syntax.text(name));
        let last = name.rsplit("::").next().unwrap_or(name);
        let text = without_marks(last, &without_literals(self.syntax, node));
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
            Writers::of(self.syntax, function, &self.plain.borrow()).changed(
                self.syntax,
                node,
                &self.frame.lent,
            )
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
        self.asked(node, whole, &values, gives, true).map(Some)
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
        let stops = own || !QUIET.contains(&name);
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
        let Some(owner) = self.outer_owner(node, &base)? else {
            return Ok(false);
        };
        if self.can_write(right) {
            return Ok(false);
        }
        let given = self.value(right)?;
        let given = self.fixed(&given);
        if left.kind() == "index_expression" {
            let at = left.named_child(1).ok_or_else(|| self.unknown(left))?;
            let at = self.value(at)?;
            let whole = format!("{owner}::index_mut");
            self.asked(node, whole, &[base, at, given], Some(Type::Unit), true)?;
        } else {
            let field = left.child_by_field_name("field");
            let field = field.map_or("value", |field| self.syntax.text(field));
            if let Some(operator) = node.child_by_field_name("operator") {
                let whole = format!("{owner}::{field} {}", self.syntax.text(operator));
                self.asked(node, whole, &[base, given], Some(Type::Unit), true)?;
            } else {
                self.counted(node)?;
                self.tells(&format!("{field} changes"), &[base, given]);
            }
        }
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
        self.asked(node, format!("{owner} in turn"), &[list], Some(gives), true)
    }

    /// Whether `node` is a pattern for one of the two cases of a `Cow`. A model holds only the value
    /// in it, and not whether the `Cow` owns it.
    fn is_cow(&self, node: Node<'t>) -> bool {
        let Some(ty) = node.child_by_field_name("type") else {
            return false;
        };
        let path = self.whole_path(self.syntax.text(ty));
        let library = ["std::borrow::", "alloc::borrow::"];
        let path = library
            .iter()
            .find_map(|held| path.strip_prefix(held))
            .unwrap_or(&path);
        let known = matches!(path, "Cow::Owned" | "Cow::Borrowed");
        let own = !self.syntax.named("choice", "Cow").is_empty();
        let held = node.kind() == "tuple_struct_pattern" && node.child_count() == 4;
        known && !own && held
    }

    /// A macro of another crate that stands where a pattern stands. It can only test the value, or
    /// give a value to a name that the code writes in the call.
    fn macro_pattern(&mut self, node: Node<'t>, subject: &Value) -> Outcome<Option<String>> {
        let text = self.syntax.text(node);
        let mut around = std::iter::successors(Some(node), Node::parent);
        let arm = around.find(|node| node.kind() == "match_arm");
        let parts = ["pattern", "value"].map(|part| arm?.child_by_field_name(part));
        let [Some(pattern), Some(body)] = parts else {
            return Err(self.unknown(node));
        };
        let guard = pattern.child_by_field_name("condition");
        let used = guard
            .into_iter()
            .chain([body])
            .map(|node| self.syntax.text(node));
        let used = used.collect::<Vec<_>>().join(" ");
        let given = node.named_children(&mut node.walk()).last();
        let given = given.map_or("", |given| self.syntax.text(given));
        let mut names = plain_words(given);
        if names
            .any(|name| self.find(name).is_some() || plain_words(&used).any(|word| word == name))
        {
            return Err(self.unknown(node));
        }
        let owner = match self.outer_owner(node, subject)? {
            Some(owner) => owner,
            None => self.kind_of(subject).unwrap_or("value").to_string(),
        };
        let whole = format!("{owner} matches {text}");
        let subject = std::slice::from_ref(subject);
        let answer = self.asked(node, whole, subject, Some(Type::Bool), false)?;
        Ok(Some(answer.text))
    }

    pub(super) fn outside_pattern(
        &mut self,
        node: Node<'t>,
        subject: &Value,
        found: &mut Found<'t>,
    ) -> Outcome<Option<String>> {
        if node.kind() == "macro_invocation" {
            return self.macro_pattern(node, subject);
        }
        let literals = ["number", "negate", "character", "text", "between"];
        let form = self.syntax.form(node);
        let literal = form.map_or(node.kind() == "float_literal", |form| {
            literals.contains(&form.kind)
        });
        if literal && matches!(self.types.head(&subject.ty), Type::Outside(_)) {
            let owner = self.outer_owner(node, subject)?.unwrap_or_default();
            let whole = format!("{owner} matches {}", self.syntax.text(node));
            let subject = std::slice::from_ref(subject);
            let test = self.asked(node, whole, subject, Some(Type::Bool), false)?;
            return Ok(Some(test.text));
        }
        if self.is_cow(node) {
            let inner = node.child(2).filter(|inner| inner.kind() != "_");
            let whole = format!("{} matches", self.whole_path("std::borrow::Cow::Owned"));
            let one = std::slice::from_ref(subject);
            let owned = self.asked(node, whole, one, Some(Type::Bool), false)?.text;
            let lent = self.syntax.text(node).contains("Borrowed");
            let test = if lent { format!("(!{owned})") } else { owned };
            let more = match inner {
                Some(inner) => self.pattern(inner, subject, found)?,
                None => None,
            };
            return Ok(Some(match more {
                Some(more) => format!("({test} && {more})"),
                None => test,
            }));
        }
        let Some(form) = form else {
            return Ok(None);
        };
        let built_in = matches!(form.kind, "some" | "none" | "good" | "bad")
            && matches!(self.types.head(&subject.ty), Type::Outside(_));
        if !built_in && !matches!(form.kind, "shape" | "case" | "name") {
            return Ok(None);
        }
        let text = self.syntax.text(node);
        let path = text.find(['(', '{', ' ']).map_or(text, |at| &text[..at]);
        let last = path.rsplit("::").next().unwrap_or(path);
        if form.kind == "shape" {
            self.names_subject(node, path, subject)?;
        }
        let outside = built_in
            || last.starts_with(char::is_uppercase) && self.outer_owner(node, subject)?.is_some();
        if !outside {
            return Ok(None);
        }
        let whole = self.whole_path(path);
        let mut names = Vec::new();
        self.leaves(node, &mut names);
        self.short_entries(node, &mut names);
        names.retain(|name| {
            let constant = name.starts_with(char::is_uppercase) || self.defines(name);
            !constant && !path.split("::").any(|word| word == *name)
        });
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

    pub(super) fn goes_away(&mut self, node: Node<'t>) -> Outcome<bool> {
        let form = self.syntax.form(node);
        let lent = form.is_some_and(|form| form.kind == "lent");
        Ok(lent
            || self.points(node)
            || self.can_write(node)
            || self.is_closure(node)
            || self.reads_lent_field(node)?)
    }

    pub(super) fn is_final(&self, node: Node<'t>) -> bool {
        self.calling.len() == 1 && self.is_last(node)
    }

    /// Whether the function answers with `node` and does nothing after it.
    pub(super) fn is_last(&self, node: Node<'t>) -> bool {
        let mut below = node;
        while let Some(above) = below.parent() {
            let mut cursor = above.walk();
            let is_last = above.named_children(&mut cursor).last() == Some(below);
            match above.kind() {
                "return_expression" | "function_item" => return true,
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
}

struct Called {
    whole: String,
    receiver: Option<Value>,
    gives: Option<Type>,
    stops: bool,
    /// The type of each parameter, when a value of it can only read.
    reads: Vec<Option<Type>>,
}

fn holds_lent(ty: &Type) -> bool {
    let mut found = false;
    if let Type::Shape(shape) = ty {
        let mut fields = shape.variants.iter().flat_map(|variant| &variant.fields);
        found = !shape.lends.is_empty() || fields.any(|(_, ty)| holds_lent(ty));
    }
    let _ = ty.with_parts(&mut |part| {
        found |= holds_lent(part);
        Some(part.clone())
    });
    found
}
