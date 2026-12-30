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
const UNWRAPS: [&str; 3] = ["expect", "unwrap", "unwrap_or_else"];

/// The names of the function that ends a value.
const DROPS: [&str; 4] = ["core::mem::drop", "drop", "mem::drop", "std::mem::drop"];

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

/// What the call that takes a lock answers.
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
        let mut kind = whole.to_string();
        let mut node = node;
        if LAZY.contains(&head(whole)) {
            let arguments = node.child_by_field_name("type_arguments");
            let arguments = arguments.map_or_else(Vec::new, Syntax::children);
            let [lock] = arguments[..] else { return };
            kind = self.whole_path(self.syntax.text(lock));
            node = lock;
        }
        if !is_lock(&kind) || self.locks.iter().any(|held| held.whole == whole) {
            return;
        }
        let arguments = node.child_by_field_name("type_arguments");
        let arguments = arguments.map_or_else(Vec::new, Syntax::children);
        if let [inner] = arguments[..] {
            let from: Module = self.from.clone();
            self.locks.push(Lock {
                whole: whole.to_string(),
                kind,
                inner,
                from,
            });
        }
    }

    /// The type of what `name` answers when it takes the lock `whole`.
    pub(super) fn taken_lock(&mut self, whole: &str, name: &str) -> Option<Type> {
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
    /// The variable in the model.
    name: String,
    /// The place of the lock in the list of the state.
    at: String,
    lock: String,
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
    fn guard_of(&self, node: Node<'t>) -> Option<Node<'t>> {
        let mut at = node;
        loop {
            let above = at.parent()?;
            let is_first = above.named_child(0) == Some(at);
            at = match above.kind() {
                "field_expression" if is_first => {
                    let field = self.syntax.text(above.child_by_field_name("field")?);
                    let call = above.parent().filter(|_| UNWRAPS.contains(&field))?;
                    call.child_by_field_name("arguments")?;
                    call
                }
                "try_expression" | "parenthesized_expression" | "await_expression" => above,
                "let_declaration" if above.child_by_field_name("value") == Some(at) => {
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
            "reference_expression" => true,
            "arguments" => above.parent().is_some_and(|call| {
                let function = call.child_by_field_name("function");
                function.is_some_and(|function| last(self.syntax.text(function)) == "drop")
            }),
            _ => false,
        }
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
        let held = self.locks.iter().find(|held| held.whole == from);
        let Some(gives) = held.and_then(|held| gives(&held.kind, name)) else {
            return false;
        };
        let guard = self.guard_of(node).map(|guard| guard.id());
        let is_read = name.ends_with("read") || name == "borrow";
        let [lock] = values else { return true };
        if is_read || !matches!(self.types.head(&lock.ty), Type::Outside(_)) {
            let reads = guard.map(|node| Guard {
                node,
                name: String::new(),
                at: String::new(),
                lock: String::new(),
            });
            self.frame.guards.extend(reads);
            return true;
        }
        let ty = match (gives, self.types.head(&answer.ty)) {
            (Gives::Value, ty) => ty,
            (Gives::Checked, Type::Result(ty, _)) | (Gives::Perhaps, Type::Option(ty)) => *ty,
            _ => return true,
        };
        let kind = self.lean_type(&lock.ty);
        let one = |held: &str| {
            let after = guard.map_or_else(|| "none".to_string(), |_| format!("(some {held})"));
            format!("Left'.{kind} {} {held} {after}", lock.text)
        };
        let new = match held_as(&self.types.head(&answer.ty), &ty) {
            Gives::Value => format!("(some ({}))", one(&answer.text)),
            Gives::Perhaps => format!("({}.map (fun held => {}))", answer.text, one("held")),
            Gives::Checked => {
                let answer = &answer.text;
                format!("((Lang.good {answer}).map (fun held => {}))", one("held"))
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
                at,
                lock: kind.clone(),
            });
        }
        self.line(format!("{COUNT} := ({STATE}.took {COUNT} {new})"));
        true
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
        let guards = guards.filter(|guard| !guard.at.is_empty() && is_lost(&guard.name));
        let lines: Vec<String> = guards
            .map(|Guard { at, lock, .. }| format!("{COUNT} := ({STATE}.loses_{lock} {COUNT} {at})"))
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
        let in_scope = |guard: &&Guard| {
            let mut scope = self.frame.scope.iter();
            !guard.name.is_empty()
                && !guard.at.is_empty()
                && scope.any(|held| held.text == guard.name)
        };
        let guards = self.frame.guards.iter().filter(in_scope);
        let guards = guards.filter(|guard| is_state || guard.name == name);
        guards.map(Guard::leaves).collect()
    }
}

impl Guard {
    fn leaves(&self) -> String {
        let Self { name, at, lock, .. } = self;
        format!("{COUNT} := ({STATE}.leaves_{lock} {COUNT} {at} {name})")
    }
}

/// How `answer` holds a value of the type `ty`.
fn held_as(answer: &Type, ty: &Type) -> Gives {
    match answer {
        Type::Result(good, _) if **good == *ty => Gives::Checked,
        Type::Option(inner) if **inner == *ty => Gives::Perhaps,
        _ => Gives::Value,
    }
}

/// The text of a model with the type of its state. The state is a number, until the code takes a
/// lock of `taken` to write. Then it also lists what the code left in each lock.
pub(super) fn recorded(taken: &[(String, String)], above: &str, body: &str) -> (String, String) {
    if taken.is_empty() {
        return (above.replace(STATE, "Int"), body.replace(STATE, "Int"));
    }
    let after = format!("{STATE}.after");
    let new = |text: &str| text.replace("Lang.afterCall", &after);
    let mut text = "/-- What the code did to a lock that it took to write: the lock, what it held `before`, and \
         what the code left `after`. `after` is `none` when the model does not know it. -/\n\
         inductive Left' where\n"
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
         {{ state with left := state.left ++ new.toList }}\n\n"
    );
    for (lock, held) in taken {
        let others = if taken.len() > 1 {
            "\n    | other => other"
        } else {
            ""
        };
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
