//! The rest of the asked function as one unknown part, from a statement that formal cannot
//! translate.

use tree_sitter::Node;

use super::{
    Refusal,
    outside::{
        COUNT,
        Reach,
    },
    shared::Writers,
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::{
        Type,
        projection,
    },
};

/// Where the unknown rest of the asked function starts, and why.
#[derive(Clone)]
pub(super) struct Rest {
    from: usize,
    why: Refusal,
}

impl Reach {
    /// Leaves the rest of the asked function unknown from the statement that formal refused, or
    /// from the one before when that failed too. There is nothing to leave when the first
    /// statement fails.
    pub(super) fn leaves_rest(&self, why: &Refusal) -> bool {
        let mut rest = self.rest.borrow_mut();
        let at = self.at.get();
        let from = match &*rest {
            Some(held) if at >= held.from => held.from - 1,
            _ => at,
        };
        if !self.cuts || from == 0 {
            return false;
        }
        let why = match rest.take() {
            Some(held) if at >= held.from => held.why,
            _ => why.clone(),
        };
        *rest = Some(Rest { from, why });
        true
    }
}

impl<'t> Translator<'_, 't> {
    pub(super) fn is_asked_body(&self, body: Node<'t>) -> bool {
        let function = body.parent();
        self.reach.cuts
            && function.is_some_and(|function| self.calling.as_slice() == [function.id()])
    }

    /// Remembers the statement of the asked function that holds `node`.
    pub(super) fn is_at(&self, node: Node<'t>) {
        let mut below = node;
        while let Some(above) = below.parent() {
            if self.is_asked_body(above) {
                let mut before = std::iter::successors(below.prev_named_sibling(), |node| {
                    node.prev_named_sibling()
                });
                let at = before.by_ref().filter(|node| !node.is_extra()).count();
                self.reach.at.set(at);
                return;
            }
            below = above;
        }
    }

    /// Whether the statement `at` of the asked function starts its unknown rest, which `nodes`
    /// holds. The model then answers what that rest answers.
    pub(super) fn starts_rest(&mut self, at: usize, nodes: &[Node<'t>]) -> Outcome<bool> {
        self.reach.at.set(at);
        let rest = self.reach.rest.borrow().clone();
        let Some(rest) = rest.filter(|rest| rest.from == at) else {
            return Ok(false);
        };
        self.rest(nodes, &rest.why).map(|()| true)
    }

    fn rest(&mut self, nodes: &[Node<'t>], why: &Refusal) -> Outcome<()> {
        let (Some(first), Some(last)) = (nodes.first(), nodes.last()) else {
            return Err(why.clone());
        };
        let function = first.parent().and_then(|body| body.parent());
        let function = function.ok_or_else(|| why.clone())?;
        let result = self.frame.result.clone();
        let known = |word: &str| self.frame.scope.iter().any(|held| held.name == word);
        if self.types.head(&result) == Type::Never
            || !self.frame.carried.is_empty()
            || self.hands_out(function)
            || Writers::strangers(self.syntax, nodes, known)
        {
            return Err(why.clone());
        }
        self.refresh_rest(*last, true)?;
        let text = self.syntax.between(*first, *last);
        let reads = self.rest_reads(text).ok_or_else(|| why.clone())?;
        let lent: Vec<&str> = self.frame.lent.clone();
        let mut parts = Vec::new();
        if lent.iter().all(|name| *name == COUNT) || self.types.head(&result) != Type::Unit {
            parts.push(result);
        }
        for name in lent.iter().filter(|name| **name != COUNT) {
            parts.push(self.variable(*first, name)?.ty);
        }
        let (count, changes) = (parts.len(), lent.len().saturating_sub(1));
        let gives = match parts.as_slice() {
            [only] => only.clone(),
            _ => Type::Tuple(parts),
        };
        let whole = self.named_after(*first, why);
        self.reach.stands_for(&whole, text);
        let found = self.asked_with(*last, whole, &reads, gives, changes)?;
        self.misses_lock();
        self.loses_all();
        let mut answers: Vec<String> = match count {
            1 => vec![found.text],
            _ => (0..count)
                .map(|at| projection(&found.text, at, count))
                .collect(),
        };
        answers.push(COUNT.to_string());
        self.line(format!("return ({})", answers.join(", ")));
        Ok(())
    }

    /// Every value in scope, because one that `text` does not name can still reach it through
    /// another one. There are none when `text` names a pointer or a function, and when the code
    /// hides a value behind another one of the same name.
    fn rest_reads(&self, text: &str) -> Option<Vec<Value>> {
        let letter = |letter: char| !letter.is_alphanumeric() && letter != '_';
        let words: Vec<&str> = text.split(letter).collect();
        let mut seen = Vec::new();
        let mut reads = Vec::new();
        for held in self.frame.scope.iter().rev() {
            if held.name == COUNT {
                continue;
            }
            if seen.contains(&held.name) {
                return None;
            }
            seen.push(held.name);
            let mut pointers = self.frame.pointers.iter();
            let bound = pointers.any(|(name, _)| *name == held.text)
                || matches!(self.types.head(&held.ty), Type::Function(_));
            if bound && words.contains(&held.name) {
                return None;
            }
            if !bound {
                reads.push(Value {
                    text: held.text.clone(),
                    ty: held.ty.clone(),
                });
            }
        }
        Some(reads)
    }
}
