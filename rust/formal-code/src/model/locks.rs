//! The value that a lock or a cell holds. Another thread can change it while the lock is free, so
//! each time the code takes the lock it gets a value that nothing is known about, of the type that
//! the lock declares. While the code holds the lock nobody else changes that value, so the model
//! follows it like a local one.

use std::fmt::Write as _;

use tree_sitter::Node;

use super::{
    modules::Module,
    outside::{
        COUNT,
        STATE,
    },
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::Type,
};

/// The types of the library that make their value at its first use, and stand for it.
const LAZY: [&str; 2] = ["std::sync::LazyLock", "once_cell::sync::Lazy"];

/// The calls that take the guard out of the answer of a lock.
pub(super) const UNWRAPS: [&str; 3] = ["expect", "unwrap", "unwrap_or_else"];

/// The names of the function that ends a value.
const DROPS: [&str; 4] = ["core::mem::drop", "drop", "mem::drop", "std::mem::drop"];

/// The line that adds an entry for code that may take a lock and that the model does not follow.
const MISSED: &str = "outside' := (Outside'.missed outside')";

/// What the state is after a function of the code that the model does not follow.
pub(super) const AFTER_OWN: &str = "Lang.afterOwn";

/// The types of the library that lend no other lock.
const PLAIN: [&str; 24] = [
    "BTreeMap",
    "BTreeSet",
    "BinaryHeap",
    "Box",
    "HashMap",
    "HashSet",
    "Option",
    "String",
    "Vec",
    "VecDeque",
    "bool",
    "char",
    "i128",
    "i16",
    "i32",
    "i64",
    "i8",
    "isize",
    "u128",
    "u16",
    "u32",
    "u64",
    "u8",
    "usize",
];

/// A lock that the code names.
#[derive(Clone)]
pub(super) struct Lock<'t> {
    whole: String,
    /// The type of the lock itself, when `whole` makes it at its first use.
    kind: String,
    inner: Node<'t>,
    /// The module whose names `inner` uses.
    from: Module,
}

/// The functions of a lock that never write what it holds.
const HARMLESS: [&str; 14] = [
    "as_ptr",
    "blocking_read",
    "borrow",
    "clear_poison",
    "clone",
    "default",
    "from",
    "into_inner",
    "is_locked",
    "is_poisoned",
    "new",
    "read",
    "try_borrow",
    "try_read",
];

/// The methods without an argument that take a lock to write, on a type that formal does not know.
const TAKES: [&str; 6] = [
    "borrow_mut",
    "lock",
    "try_borrow_mut",
    "try_lock",
    "try_write",
    "write",
];

/// What the call that takes a lock answers.
#[derive(Clone, Copy, PartialEq)]
enum Gives {
    Value,
    /// An error when a thread stopped while it held the lock.
    Checked,
    /// Nothing when another thread holds the lock.
    Perhaps,
}

fn last(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

fn on_one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn head(whole: &str) -> &str {
    whole.split('<').next().unwrap_or(whole).trim()
}

fn is_lock(whole: &str) -> bool {
    matches!(
        head(whole),
        "std::sync::Mutex"
            | "std::sync::RwLock"
            | "parking_lot::Mutex"
            | "parking_lot::RwLock"
            | "tokio::sync::Mutex"
            | "tokio::sync::RwLock"
            | "std::cell::RefCell"
            | "core::cell::RefCell"
    )
}

/// The type that `node` guards, when `whole` is the guard of a lock. A guard is the value that it
/// guards, as a `Box` is the value in it.
pub(super) fn guarded<'t>(whole: &str, node: Node<'t>) -> Option<Node<'t>> {
    let (from, name) = head(whole).rsplit_once("::")?;
    let known = match name {
        "MutexGuard" | "RwLockReadGuard" | "RwLockWriteGuard" => {
            matches!(from, "std::sync" | "parking_lot" | "tokio::sync")
        }
        "Ref" | "RefMut" => matches!(from, "std::cell" | "core::cell"),
        _ => false,
    };
    let arguments = node
        .child_by_field_name("type_arguments")
        .filter(|_| known)?;
    let mut held = Syntax::children(arguments);
    held.retain(|argument| argument.kind() != "lifetime");
    match held[..] {
        [inner] => Some(inner),
        _ => None,
    }
}

fn gives(whole: &str, name: &str) -> Option<Gives> {
    let from = head(whole);
    let takes = match last(from) {
        "Mutex" => name == "lock",
        "RwLock" => matches!(name, "read" | "write"),
        _ => matches!(name, "borrow" | "borrow_mut"),
    };
    let tries = match last(from) {
        "Mutex" => name == "try_lock",
        "RwLock" => matches!(name, "try_read" | "try_write"),
        _ => false,
    };
    match from.split("::").next()? {
        "std" if takes && last(from) != "RefCell" => Some(Gives::Checked),
        "parking_lot" if tries => Some(Gives::Perhaps),
        _ => takes.then_some(Gives::Value),
    }
}

impl<'t> Translator<'_, 't> {
    /// Remembers what the lock `whole` holds, as `node` writes its type.
    pub(super) fn note_lock(&mut self, whole: &str, node: Node<'t>) {
        let whole = &on_one_line(whole);
        let mut kind = whole.clone();
        let mut node = node;
        if LAZY.contains(&head(whole)) {
            let arguments = node.child_by_field_name("type_arguments");
            let arguments = arguments.map_or_else(Vec::new, Syntax::children);
            let [lock] = arguments[..] else { return };
            kind = self.whole_path(self.syntax.text(lock));
            node = lock;
        }
        if !is_lock(&kind) || self.locks.iter().any(|held| held.whole == *whole) {
            return;
        }
        let arguments = node.child_by_field_name("type_arguments");
        let arguments = arguments.map_or_else(Vec::new, Syntax::children);
        if let [inner] = arguments[..] {
            let from: Module = self.from.clone();
            self.locks.push(Lock {
                whole: whole.clone(),
                kind,
                inner,
                from,
            });
        }
    }

    /// The type of what `name` answers when it takes the lock `whole`.
    pub(super) fn taken_lock(&mut self, whole: &str, name: &str) -> Option<Type> {
        let whole = on_one_line(whole);
        let held = self.locks.iter().find(|held| held.whole == whole)?;
        let gives = gives(&held.kind, name)?;
        let (inner, from) = (held.inner, held.from.clone());
        let before = std::mem::replace(&mut self.from, from);
        let ty = self.ty(inner);
        self.from = before;
        let ty = Box::new(ty.ok()?);
        Some(match gives {
            Gives::Value => *ty,
            Gives::Perhaps => Type::Option(ty),
            Gives::Checked => {
                let fault = self.foreign_type("std::sync::PoisonError");
                Type::Result(ty, Box::new(fault))
            }
        })
    }
}

/// A variable that holds what a lock guards, while the code can write it.
#[derive(Clone)]
pub(super) struct Guard {
    /// The statement that declares it.
    node: usize,
    /// The variable in the model, once the statement declared it.
    name: String,
    /// The place of the lock in the list of the state and the name of its type, unless the code only
    /// reads what the lock holds.
    written: Option<(String, String)>,
}

/// The rest of the code that names `name` after the statement `node`, as nodes.
fn uses<'t>(syntax: &Syntax<'t>, node: Node<'t>, name: &str) -> Vec<Node<'t>> {
    let mut found = Vec::new();
    let mut left: Vec<Node<'t>> =
        std::iter::successors(node.next_named_sibling(), Node::next_named_sibling).collect();
    while let Some(node) = left.pop() {
        if matches!(node.kind(), "identifier" | "shorthand_field_identifier")
            && syntax.text(node) == name
        {
            found.push(node);
        }
        left.extend(Syntax::children(node));
    }
    found
}

impl<'t> Translator<'_, 't> {
    /// The statement `let mut x = …` whose value is what the lock guards, when `node` takes the lock.
    fn guard_of(&self, node: Node<'t>, gives: Gives) -> Option<Node<'t>> {
        let mut at = node;
        let mut opened = 0;
        loop {
            let above = at.parent()?;
            let is_first = above.named_child(0) == Some(at);
            at = match above.kind() {
                "field_expression" if is_first => {
                    let field = self.syntax.text(above.child_by_field_name("field")?);
                    let is_other = gives == Gives::Perhaps && field == "unwrap_or_else";
                    let opens = UNWRAPS.contains(&field) && !is_other;
                    let call = above.parent().filter(|_| opens)?;
                    call.child_by_field_name("arguments")?;
                    opened += 1;
                    call
                }
                "try_expression" => {
                    opened += 1;
                    above
                }
                "parenthesized_expression" | "await_expression" => above,
                "let_declaration" if above.child_by_field_name("value") == Some(at) => {
                    if opened != usize::from(gives != Gives::Value) {
                        return None;
                    }
                    let name = above.child_by_field_name("pattern")?;
                    let name = (name.kind() == "identifier").then(|| self.syntax.text(name))?;
                    let uses = uses(self.syntax, above, name);
                    let stays = uses.into_iter().all(|node| self.keeps_guard(node));
                    return stays.then_some(above);
                }
                _ => return None,
            };
        }
    }

    /// Whether the code uses the guard `node` without moving it to another place.
    fn keeps_guard(&self, node: Node<'t>) -> bool {
        let Some(above) = node.parent() else {
            return false;
        };
        let is_first = above.named_child(0) == Some(node);
        match above.kind() {
            "field_expression" | "index_expression" => is_first,
            "unary_expression" => self.syntax.text(above).starts_with('*'),
            "reference_expression" => {
                !Self::is_mutable_reference(above) || self.lends_content(above)
            }
            "arguments" => above.parent().is_some_and(|call| {
                let function = call.child_by_field_name("function");
                function.is_some_and(|function| {
                    let name = self.syntax.text(function);
                    let outside = self.is_outside(name) || self.is_missing(name);
                    outside && DROPS.contains(&self.whole_path(name).as_str())
                })
            }),
            _ => false,
        }
    }

    /// Whether `lent`, a `&mut` of a guard, goes to a function of the code that takes what the guard
    /// holds. A function that takes the guard itself can put another one in its place.
    fn lends_content(&self, lent: Node<'t>) -> bool {
        let Some(arguments) = lent.parent().filter(|node| node.kind() == "arguments") else {
            return false;
        };
        let called = arguments
            .parent()
            .and_then(|call| call.child_by_field_name("function"));
        let Some(called) = called else { return false };
        let is_method = called.kind() == "field_expression";
        let name = called
            .child_by_field_name(if is_method { "field" } else { "name" })
            .unwrap_or(called);
        let [function] = self.syntax.named("function", self.syntax.text(name))[..] else {
            return false;
        };
        let taken = function.child_by_field_name("parameters");
        let mut taken = taken.map_or_else(Vec::new, Syntax::children);
        if is_method
            && taken
                .first()
                .is_some_and(|own| own.kind() == "self_parameter")
        {
            taken.remove(0);
        }
        let at = Syntax::children(arguments)
            .iter()
            .position(|argument| *argument == lent);
        let ty = at
            .and_then(|at| taken.get(at))
            .and_then(|taken| taken.child_by_field_name("type"));
        let Some(ty) = ty.filter(|ty| ty.kind() == "reference_type") else {
            return false;
        };
        let generics = function.child_by_field_name("type_parameters");
        let generics = generics.map_or("", |generics| self.syntax.text(generics));
        let part = |letter: char| !letter.is_alphanumeric() && letter != '_';
        let is_content = |word: &str| {
            PLAIN.contains(&word)
                || !self.syntax.named("record", word).is_empty()
                || !self.syntax.named("choice", word).is_empty()
        };
        let words = self.syntax.text(ty).split(part);
        let mut words = words.filter(|word| !matches!(*word, "" | "mut" | "std" | "collections"));
        words.all(|word| is_content(word) && !generics.split(part).any(|held| held == word))
    }

    /// Records in the state that `node` takes the lock `whole` to write, with what the lock holds
    /// then. It says whether `node` takes a lock.
    pub(super) fn records_lock(
        &mut self,
        node: Node<'t>,
        whole: &str,
        values: &[Value],
        answer: &Value,
    ) -> bool {
        let Some((from, name)) = whole.rsplit_once("::") else {
            return false;
        };
        let from = on_one_line(from);
        let held = self.locks.iter().find(|held| held.whole == from);
        let kind = held.map_or(from, |held| held.kind.clone());
        if HARMLESS.contains(&name) && !matches!(name, "read" | "borrow" | "try_read") {
            return false;
        }
        if !is_lock(&kind) {
            if values.len() == 1 && TAKES.contains(&name) {
                self.misses_lock();
            }
            return false;
        }
        let is_read = HARMLESS.contains(&name);
        let known = held.is_some().then(|| gives(&kind, name)).flatten();
        let ty = known.and_then(|gives| match (gives, self.types.head(&answer.ty)) {
            (Gives::Value, ty) => Some(ty),
            (Gives::Checked, Type::Result(ty, _)) | (Gives::Perhaps, Type::Option(ty)) => Some(*ty),
            _ => None,
        });
        let (Some(gives), Some(ty), [lock]) = (known, ty, values) else {
            if !is_read {
                self.misses_lock();
            }
            return known.is_some();
        };
        let guard = self.guard_of(node, gives).map(|guard| guard.id());
        if is_read {
            let reads = guard.map(|node| Guard {
                node,
                name: String::new(),
                written: None,
            });
            self.frame.guards.extend(reads);
            return true;
        }
        if !matches!(self.types.head(&lock.ty), Type::Outside(_)) {
            self.misses_lock();
            return true;
        }
        let kind = self.lean_type(&lock.ty);
        let one = |held: &str| {
            let after = guard.map_or_else(|| "none".to_string(), |_| format!("(some {held})"));
            format!("Left'.{kind} {} {held} {after}", lock.text)
        };
        let new = match gives {
            Gives::Value => format!("(some ({}))", one(&answer.text)),
            Gives::Perhaps => format!("({}.map (fun held => {}))", answer.text, one("held")),
            Gives::Checked => {
                let answer = &answer.text;
                format!(
                    "(some (((Lang.good {answer}).map (fun held => {})).getD Left'.unknown))",
                    one("held")
                )
            }
        };
        if !self.taken.iter().any(|(held, _)| *held == lock.ty) {
            self.taken.push((lock.ty.clone(), ty));
        }
        if let Some(node) = guard {
            let at = self.fresh();
            self.line(format!("let {at} : Nat := {COUNT}.left.length"));
            self.frame.guards.push(Guard {
                node,
                name: String::new(),
                written: Some((at, kind.clone())),
            });
        }
        self.line(format!("{COUNT} := ({STATE}.took {COUNT} {new})"));
        true
    }

    /// Says in the state that the code here may take a lock that the model does not follow.
    pub(super) fn misses_lock(&mut self) {
        self.line(MISSED.to_string());
    }

    /// Ends the scope of each variable after the first `kept`, and what the state follows of them.
    pub(super) fn end_scope(&mut self, kept: usize) {
        self.frame.scope.truncate(kept);
        let scope = &self.frame.scope;
        self.frame.guards.retain(|guard| {
            guard.name.is_empty() || scope.iter().any(|held| held.text == guard.name)
        });
    }

    /// The call `drop(x)`. It does nothing to a value that no code of its own ends, and to a guard,
    /// because the lock keeps what the guard held.
    pub(super) fn let_go(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        whole: &str,
    ) -> Outcome<Option<Value>> {
        let arguments = form
            .part("arguments")
            .map_or_else(Vec::new, Syntax::children);
        let ([argument], true) = (arguments.as_slice(), DROPS.contains(&whole)) else {
            return Ok(None);
        };
        let value = self.value(*argument)?;
        let is_guard = self
            .frame
            .guards
            .iter()
            .any(|guard| guard.name == value.text);
        if !is_guard {
            self.owns(node, &value.ty);
            if self.drops(&value.ty) || self.may_end_outside(&value.ty) {
                return self
                    .asked(node, whole.to_string(), &[value], Some(Type::Unit), true)
                    .map(Some);
            }
        }
        Ok(Some(Value {
            text: "()".to_string(),
            ty: Type::Unit,
        }))
    }

    /// Whether a value of the type `ty` can hold one of outside code, which can end in its own way.
    fn may_end_outside(&self, ty: &Type) -> bool {
        self.types
            .settled(ty, self.integer)
            .is_none_or(|ty| ty.holds_outside() || matches!(ty, Type::Function(_)))
    }

    /// Follows the variable that the statement `node` declares, when it holds what a lock guards.
    pub(super) fn guards_from(&mut self, node: Node<'t>) {
        let Some(held) = self.frame.scope.last().map(|held| held.text.clone()) else {
            return;
        };
        self.frame.guards.retain(|guard| guard.name != held);
        let mut guards = self.frame.guards.iter_mut();
        let Some(guard) = guards.find(|guard| guard.node == node.id()) else {
            return;
        };
        guard.name.clone_from(&held);
    }

    /// The types of the locks that the code takes to write, each with the type that it holds.
    pub(super) fn locks_taken(&self) -> Vec<(String, String)> {
        let kept = |ty: &Type| Some(self.types.kept(ty, self.integer)?.lean());
        let taken = self.taken.iter();
        taken
            .filter_map(|(lock, held)| Some((kept(lock)?, kept(held)?)))
            .collect()
    }

    /// Says in the state that the model does not know what the code leaves in a lock, when `names` lead
    /// to it. Unknown code can keep a reference to them and change them later.
    pub(super) fn loses(&mut self, names: &[&'t str]) {
        let mut held: Vec<&str> = names.iter().flat_map(|name| self.led_to(name)).collect();
        held.extend(names);
        let held: Vec<String> = held
            .iter()
            .filter_map(|name| Some(self.find(name)?.text.clone()))
            .collect();
        self.lost(&|name| held.iter().any(|held| held == name));
    }

    /// Says the same of each lock that the code holds.
    pub(super) fn loses_all(&mut self) {
        self.lost(&|name| !name.is_empty());
    }

    fn lost(&mut self, is_lost: &dyn Fn(&str) -> bool) {
        let guards = self.frame.guards.iter();
        let guards = guards.filter(|guard| is_lost(&guard.name));
        let lines: Vec<String> = guards
            .filter_map(|guard| guard.written.as_ref())
            .map(|(at, lock)| format!("{COUNT} := ({STATE}.loses_{lock} {COUNT} {at})"))
            .collect();
        for line in lines {
            self.line(line);
        }
    }

    /// Whether the variable `name` holds what a lock guards.
    pub(super) fn is_guard(&self, name: &str) -> bool {
        let held = self.find(name);
        let mut guards = self.frame.guards.iter();
        held.is_some_and(|held| guards.any(|guard| guard.name == held.text))
    }

    /// The lines that tell the state what the code leaves in each lock, after the line `text`.
    pub(super) fn left_after(&self, text: &str) -> Vec<String> {
        let Some((name, value)) = text.split_once(" := ") else {
            return Vec::new();
        };
        let is_state = name == COUNT
            && !value.starts_with("(Lang.")
            && !value.starts_with(&format!("({STATE}."));
        let guards = self.frame.guards.iter();
        let guards = guards.filter(|guard| !guard.name.is_empty());
        let guards = guards.filter(|guard| is_state || guard.name == name);
        guards.filter_map(Guard::leaves).collect()
    }
}

impl Guard {
    fn leaves(&self) -> Option<String> {
        let (at, lock) = self.written.as_ref()?;
        let name = &self.name;
        Some(format!(
            "{COUNT} := ({STATE}.leaves_{lock} {COUNT} {at} {name})"
        ))
    }
}

/// The text of a model with the type of its state. The state is a number, until the code takes a
/// lock of `taken` to write. Then it also lists what the code left in each lock.
pub(super) fn recorded(taken: &[(String, String)], above: &str, body: &str) -> (String, String) {
    if taken.is_empty() {
        let plain = |text: &str| {
            let lines = text.split_inclusive('\n');
            let lines = lines.filter(|line| line.trim() != MISSED);
            let text: String = lines.collect();
            text.replace(AFTER_OWN, "Lang.afterCall")
                .replace(STATE, "Int")
        };
        return (plain(above), plain(body));
    }
    let after = format!("{STATE}.after");
    let new = |text: &str| {
        text.replace(AFTER_OWN, &format!("{STATE}.afterOwn"))
            .replace("Lang.afterCall", &after)
    };
    let mut text = "/-- What the code did to a lock that it took to write: the lock, what it held `before`, and \
         what the code left `after`. `after` is `none` when the model does not know it. `unknown` \
         stands for code here that may take locks, and that the model does not follow. -/\n\
         inductive Left' where\n  | unknown\n"
        .to_string();
    for (lock, held) in taken {
        let _ = writeln!(
            text,
            "  | {lock} (lock : {lock}) (before : {held}) (after : Option {held})"
        );
    }
    let _ = write!(
        text,
        "  deriving DecidableEq, Repr\n\n/-- What ran outside of this code. `calls` counts the \
         unknown calls. `left` lists the locks that the code here took to write, the oldest first. \
         A lock that unknown code takes is not in it. -/\nstructure {STATE} where\n  calls : Int\n  \
         left : List Left' := []\n  deriving DecidableEq, Repr, Inhabited\n\n\
         instance (n : Nat) : OfNat {STATE} n := ⟨{{ calls := n }}⟩\n\n\
         def {after} {{α : Type}} (state : {STATE}) (call : String) (got : α) : {STATE} :=\n  \
         {{ state with calls := Lang.afterCall state.calls call got }}\n\n\
         def {STATE}.took (state : {STATE}) (new : Option Left') : {STATE} :=\n  \
         {{ state with left := state.left ++ new.toList }}\n\n\
         def {STATE}.missed (state : {STATE}) : {STATE} :=\n  \
         {{ state with left := state.left ++ [.unknown] }}\n\n\
         def {STATE}.afterOwn {{α : Type}} (state : {STATE}) (call : String) (got : α) : {STATE} :=\n  \
         ({after} state call got).missed\n\n"
    );
    for (lock, held) in taken {
        let others = "\n    | other => other";
        let _ = write!(
            text,
            "def {STATE}.leaves_{lock} (state : {STATE}) (at' : Nat) (now : {held}) : {STATE} :=\n  \
             {{ state with left := state.left.modify at' fun\n    | .{lock} lock before after => \
             .{lock} lock before (after.map fun _ => now){others} }}\n\n\
             def {STATE}.loses_{lock} (state : {STATE}) (at' : Nat) : {STATE} :=\n  \
             {{ state with left := state.left.modify at' fun\n    | .{lock} lock before _ => \
             .{lock} lock before none{others} }}\n\n"
        );
    }
    (text + &new(above), new(body))
}
