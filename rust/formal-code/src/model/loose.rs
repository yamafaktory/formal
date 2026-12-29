//! The variables that unknown code can still change after its call, through a reference that its
//! answer keeps. The model gives such a variable an unknown value again before each statement that
//! uses it, and before the function returns.

use tree_sitter::Node;

use super::{
    Refusal,
    outside::WITH,
    shared::{
        Writers,
        is_label,
        mentioned,
    },
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
};

/// One variable of a function, and the call after which other code can change it.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Loose {
    function: usize,
    name: String,
    /// Where the function can meet a changed value first: at the call, or at the loop around it.
    from: usize,
    call: (usize, usize),
}

/// One unknown part, by its place in the function that holds it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Covered {
    function: usize,
    node: usize,
    at: (usize, usize),
}

const LOOPS: [&str; 3] = ["for_expression", "loop_expression", "while_expression"];

/// The code whose blocks hold statements that formal reads one by one.
const PARTED: [&str; 12] = [
    "else_clause",
    "expression_statement",
    "for_expression",
    "if_expression",
    "let_declaration",
    "loop_expression",
    "match_arm",
    "match_block",
    "match_expression",
    "return_expression",
    "unsafe_block",
    "while_expression",
];

/// What a statement does with the values around it, without the statements in its blocks.
#[derive(Default)]
struct Uses<'t> {
    names: Vec<(usize, &'t str)>,
    closures: Vec<Node<'t>>,
    writes: Vec<Node<'t>>,
    /// The blocks whose statements formal reads one by one.
    blocks: Vec<Node<'t>>,
}

impl<'t> Translator<'_, 't> {
    /// What to remember about `names` when the answer of `node` can keep a reference to them. There
    /// is nothing when formal cannot find each later use of one of them.
    pub(super) fn loose_after(&self, node: Node<'t>, names: &[&'t str]) -> Vec<Loose> {
        let mut around: Vec<Node<'t>> = Vec::new();
        let mut function = None;
        for above in std::iter::successors(node.parent(), Node::parent) {
            match above.kind() {
                "function_item" => {
                    function = Some(above);
                    break;
                }
                "closure_expression" | "async_block" => return Vec::new(),
                _ => around.push(above),
            }
        }
        let own = self.frame.function != 0 && self.frame.closure == 0;
        let Some(function) = function.filter(|_| self.reach.open && own) else {
            return Vec::new();
        };
        if self.is_risky(node) || self.names_pointer(self.syntax.text(function), &mut Vec::new()) {
            return Vec::new();
        }
        let asked = self.calling.len() == 1;
        let followed = names.iter().all(|name| {
            !self.is_pointer(name)
                && (asked || !self.frame.lent.contains(name))
                && (self.changeable(node, name).is_ok() || self.is_hidden(name))
                && self.find(name).is_some()
                && self.bindings(function, name) <= 1
        });
        if !followed {
            return Vec::new();
        }
        let looped = around.iter().rfind(|above| LOOPS.contains(&above.kind()));
        let from = looped.map_or(node.start_byte(), Node::start_byte);
        let loose = names.iter().map(|name| Loose {
            function: self.frame.function,
            name: (*name).to_string(),
            from,
            call: (node.start_byte(), node.end_byte()),
        });
        loose.collect()
    }

    /// Remembers that a value which `node` makes can change each of `names` until it goes away.
    /// Answers `false` when formal cannot find each use of one of them.
    pub(super) fn loosen_all(&self, node: Node<'t>, function: usize, names: &[&'t str]) -> bool {
        let above = std::iter::successors(node.parent(), Node::parent);
        let around: Vec<Node<'t>> = above
            .take_while(|above| above.kind() != "function_item")
            .collect();
        let inner =
            |above: &Node<'t>| ["closure_expression", "async_block"].contains(&above.kind());
        let outer = around.last().map_or(node, |last| *last).parent();
        let Some(outer) = outer.filter(|_| !around.iter().any(inner)) else {
            return false;
        };
        if self.names_pointer(self.syntax.text(outer), &mut Vec::new())
            || names.iter().any(|name| self.bindings(outer, name) > 1)
        {
            return false;
        }
        let looped = around.iter().rfind(|above| LOOPS.contains(&above.kind()));
        let from = looped.map_or(node.start_byte(), Node::start_byte);
        let loose = names.iter().map(|name| Loose {
            function,
            name: (*name).to_string(),
            from,
            call: (node.start_byte(), node.end_byte()),
        });
        let loose: Vec<Loose> = loose.collect();
        self.reach.loose.borrow_mut().extend(loose.iter().cloned());
        self.reach.needed.borrow_mut().extend(loose);
        true
    }

    fn bindings(&self, node: Node<'t>, name: &str) -> usize {
        let pattern = node.child_by_field_name("pattern");
        let own = pattern.is_some_and(|held| Writers::names(self.syntax, held).contains(&name));
        let inner = Syntax::children(node).into_iter();
        inner.fold(usize::from(own), |sum, child| {
            sum + self.bindings(child, name)
        })
    }

    /// Whether the model already treats each of `loose` as a value that other code can change. When
    /// it does not, formal remembers them and translates the function again.
    pub(super) fn is_loose(&self, loose: &[Loose], why: &Refusal) -> Outcome<bool> {
        if loose.is_empty() {
            return Ok(false);
        }
        if loose.iter().any(|held| self.is_gone(held)) {
            return Ok(false);
        }
        let mut known = self.reach.loose.borrow_mut();
        let before = known.len();
        known.extend(loose.iter().cloned());
        if known.len() > before {
            return Err(why.clone());
        }
        self.reach.needed.borrow_mut().extend(loose.iter().cloned());
        Ok(true)
    }

    /// Remembers that `node` is one unknown part.
    pub(super) fn covers(&self, node: Node<'t>) {
        self.reach.covered.borrow_mut().insert(Covered {
            function: self.frame.function,
            node: node.id(),
            at: (node.start_byte(), node.end_byte()),
        });
    }

    /// Whether the call that `loose` names lies inside a larger unknown part, so that the model does
    /// not hold it.
    fn is_gone(&self, loose: &Loose) -> bool {
        let blanks = self.reach.blanks.borrow();
        let hopeless = self.reach.hopeless.borrow();
        self.reach.covered.borrow().iter().any(|held| {
            held.function == loose.function
                && held.at != loose.call
                && held.at.0 <= loose.call.0
                && loose.call.1 <= held.at.1
                && blanks.contains_key(&held.node)
                && !hopeless.contains(&held.node)
        })
    }

    /// Gives an unknown value to each loose variable that the statement `node` uses.
    pub(super) fn refresh(&mut self, node: Node<'t>) -> Outcome<()> {
        if self.frame.closure != 0 || self.reach.loose.borrow().is_empty() {
            return Ok(());
        }
        let loose = self.reach.loose.borrow().clone();
        let whole = self.is_blank(node);
        if whole {
            self.covers(node);
        }
        let own = |held: &&Loose| held.function == self.frame.function && !self.is_gone(held);
        let loose: Vec<Loose> = loose.iter().filter(own).cloned().collect();
        if loose.is_empty() {
            return Ok(());
        }
        let mut uses = Uses::default();
        let form = self.syntax.form(node).map_or("", |form| form.kind);
        if !whole && ["block", "discard", "once"].contains(&form) {
            return Ok(());
        }
        self.uses(node, !whole, &mut uses);
        let mut fresh: Vec<&'t str> = Vec::new();
        for held in &loose {
            let mut own = uses.names.iter().filter(|(_, name)| *name == held.name);
            let Some((_, name)) = own.next() else {
                continue;
            };
            if !whole && self.uses_twice(node, &uses, held) {
                return Err(refusal(
                    node,
                    "code that formal cannot translate can keep a reference to what it changes",
                ));
            }
            if held.from <= node.start_byte() && !fresh.contains(name) {
                fresh.push(name);
            }
        }
        for name in fresh {
            self.renew(node, name)?;
        }
        Ok(())
    }

    /// Gives an unknown value to each loose variable that the caller gets back, or to every one when
    /// `all` holds.
    pub(super) fn refresh_rest(&mut self, node: Node<'t>, all: bool) -> Outcome<()> {
        for name in self.loose_at(node, all) {
            self.renew(node, name)?;
        }
        Ok(())
    }

    pub(super) fn loose_at(&self, node: Node<'t>, all: bool) -> Vec<&'t str> {
        let loose = self.reach.loose.borrow();
        let mut names: Vec<&'t str> = Vec::new();
        for held in &self.frame.scope {
            let is_loose = loose.iter().any(|loose| {
                loose.function == self.frame.function
                    && !self.is_gone(loose)
                    && loose.from <= node.end_byte()
                    && loose.name == held.name
            });
            let seen = names.contains(&held.name);
            if is_loose && !seen && (all || self.frame.lent.contains(&held.name)) {
                names.push(held.name);
            }
        }
        names
    }

    fn renew(&mut self, node: Node<'t>, name: &'t str) -> Outcome<()> {
        let Some(held) = self.find(name) else {
            return Ok(());
        };
        if self.is_pointer(name) || self.changeable(node, name).is_err() && !self.is_hidden(name) {
            return Err(refusal(
                node,
                "the code decides itself what happens when a value that can change this one goes away",
            ));
        }
        let function = self.open.last().map_or("", String::as_str);
        let whole = format!("{function}::{name}{WITH}each change through a reference to it");
        let ty = held.ty.clone();
        let found = self.asked(node, whole, std::slice::from_ref(&held), Some(ty), true)?;
        self.store(&held.text, &found.text);
        Ok(())
    }

    fn is_blank(&self, node: Node<'t>) -> bool {
        self.reach.blanks.borrow().contains_key(&node.id())
            && !self.reach.hopeless.borrow().contains(&node.id())
    }

    fn uses(&self, node: Node<'t>, parted: bool, found: &mut Uses<'t>) {
        let parted = parted && !self.is_blank(node);
        match node.kind() {
            "identifier"
            | "self"
            | "shorthand_field_identifier"
            | "string_literal"
            | "raw_string_literal" => {
                let mut names = std::collections::HashSet::new();
                mentioned(self.syntax, node, &mut names);
                let at = node.start_byte();
                found.names.extend(names.into_iter().map(|name| (at, name)));
                return;
            }
            "closure_expression" | "async_block" => found.closures.push(node),
            "assignment_expression" if is_label(self.syntax, node) => {}
            "assignment_expression" | "compound_assignment_expr" => found.writes.push(node),
            _ => {}
        }
        let parts = parted && PARTED.contains(&node.kind());
        for child in Syntax::children(node) {
            let is_loop = node.kind() == "while_expression";
            if parts && (child.kind() == "block" || is_loop) {
                found.blocks.push(child);
            } else {
                self.uses(child, parts, found);
            }
        }
    }

    /// Whether the statement can use the variable after other code in it changed the variable.
    fn uses_twice(&self, node: Node<'t>, uses: &Uses<'t>, loose: &Loose) -> bool {
        let holds = |node: &Node<'t>, at: usize| node.start_byte() <= at && at < node.end_byte();
        let own = uses.names.iter().filter(|(_, name)| *name == loose.name);
        let own: Vec<usize> = own.map(|(at, _)| *at).collect();
        let apart = uses.blocks.iter().any(|block| holds(block, loose.call.0));
        let called =
            !apart && holds(&node, loose.call.0) && own.iter().any(|at| *at >= loose.call.1);
        let closed = uses
            .closures
            .iter()
            .any(|closure| own.iter().any(|at| holds(closure, *at)));
        if called || closed {
            return true;
        }
        let target = |write: &Node<'t>| {
            let left = write.child_by_field_name("left");
            left.is_some_and(|left| {
                self.root(left) == Some(loose.name.as_str())
                    && own.iter().all(|at| holds(&left, *at))
            })
        };
        let last = match uses.writes.as_slice() {
            [] => own.iter().max().copied().unwrap_or(0),
            [write] if own.len() == 1 && target(write) => return false,
            _ => usize::MAX,
        };
        let mut others = uses.names.iter();
        others.any(|(at, name)| {
            *at < last
                && *name != loose.name
                && !is_parameter(self.syntax, node, name)
                && self.can_hold(name)
        })
    }

    /// Whether the local `name` can hold a reference to another variable.
    fn can_hold(&self, name: &str) -> bool {
        let Some(held) = self.find(name) else {
            return false;
        };
        let mut unknown = Vec::new();
        self.types.unknowns(&held.ty, &mut unknown);
        unknown.retain(|ty| !self.types.is_number(ty));
        !unknown.is_empty() || !self.is_plain(&held.ty)
    }

    /// The value of an answer that the function computed before a loose variable changes again.
    pub(super) fn before_refresh(&mut self, node: Node<'t>, text: &str) -> Outcome<String> {
        let text = text.to_string();
        if self.loose_at(node, false).is_empty() {
            return Ok(text);
        }
        let ty = self.frame.result.clone();
        let held = self.fixed(&Value { text, ty });
        self.refresh_rest(node, false)?;
        Ok(held.text)
    }
}

/// Whether `name` is a parameter of the function around `node`. A parameter holds no reference to a
/// variable that the function still uses, because what it refers to lives longer than the function.
fn is_parameter(syntax: &Syntax<'_>, node: Node<'_>, name: &str) -> bool {
    let mut around = std::iter::successors(Some(node), Node::parent);
    let function = around.find(|node| node.kind() == "function_item");
    let list = function.and_then(|function| function.child_by_field_name("parameters"));
    let mut held = list.map_or_default(Syntax::children).into_iter();
    held.any(|child| match child.child_by_field_name("pattern") {
        Some(pattern) => syntax.text(pattern) == name,
        None => name == "self" && child.kind() == "self_parameter",
    })
}
