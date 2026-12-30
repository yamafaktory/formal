//! The value that a lock or a cell holds. Another thread can change it while the lock is free, so
//! each time the code takes the lock it gets a value that nothing is known about, of the type that
//! the lock declares. While the code holds the lock nobody else changes that value, so the model
//! follows it like a local one.

use tree_sitter::Node;

use super::{
    modules::Module,
    translate::Translator,
    types::Type,
};

/// The types of the library that make their value at its first use, and stand for it.
const LAZY: [&str; 2] = ["std::sync::LazyLock", "once_cell::sync::Lazy"];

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
    let mut held = super::syntax::Syntax::children(arguments);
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
            let arguments = arguments.map_or_else(Vec::new, super::syntax::Syntax::children);
            let [lock] = arguments[..] else { return };
            kind = self.whole_path(self.syntax.text(lock));
            node = lock;
        }
        if !is_lock(&kind) || self.locks.iter().any(|held| held.whole == whole) {
            return;
        }
        let arguments = node.child_by_field_name("type_arguments");
        let arguments = arguments.map_or_else(Vec::new, super::syntax::Syntax::children);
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
