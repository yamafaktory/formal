//! The uses of a lock, an atomic, a channel or the end of a task, and the plain code around them.

use std::fmt::Write as _;

use tree_sitter::Node;

use super::{
    code::{
        ENDED,
        Kind,
        Outcome,
        S,
        Use,
        Writer,
        refused,
    },
    names::{
        Held,
        any,
        children,
        method,
        plain,
    },
};

/// The way from a use to its value: the call itself, whether the code awaits it, and whether it
/// unwraps the answer.
pub(super) struct Core<'t> {
    node: Node<'t>,
    awaited: bool,
    pub(super) unwrapped: bool,
}

fn core<'t>(node: Node<'t>, text: &str) -> Core<'t> {
    let mut found = Core {
        node: plain(node),
        awaited: false,
        unwrapped: false,
    };
    loop {
        let node = found.node;
        if node.kind() == "await_expression"
            && !found.awaited
            && let Some(inner) = node.named_child(0)
        {
            found.node = plain(inner);
            found.awaited = true;
            continue;
        }
        let function = node.child_by_field_name("function");
        let function = function.filter(|function| function.kind() == "field_expression");
        if let Some(function) = function
            && let Some(method) = function.child_by_field_name("field")
            && !(found.unwrapped || found.awaited)
            && ["unwrap", "expect"].contains(&&text[method.byte_range()])
            && let Some(inner) = function.child_by_field_name("value")
        {
            found.node = plain(inner);
            found.unwrapped = true;
            continue;
        }
        return found;
    }
}

impl<'t> Writer<'t> {
    /// The value that a use reaches, with the method it calls. A task that the code awaits has none.
    pub(super) fn used(&self, node: Node<'t>) -> Option<(Core<'t>, Held, &'t str)> {
        let core = core(node, self.text);
        let is_named = |node: Node<'t>| node.kind() == "identifier" || self.started(node).is_some();
        if is_named(core.node) {
            let held = self.find(self.of(core.node))?.clone();
            let ends = core.awaited && matches!(held, Held::Handle(_));
            return ends.then_some((core, held, "join"));
        }
        let function = core.node.child_by_field_name("function")?;
        let method = self.of(function.child_by_field_name("field")?);
        let owner = plain(function.child_by_field_name("value")?);
        if !is_named(owner) {
            return None;
        }
        let held = self.find(self.of(owner))?.clone();
        let known = match &held {
            Held::Shared(_) | Held::Sender(..) => method != "clone",
            Held::Receiver(..) => !["iter", "into_iter"].contains(&method),
            Held::Handle(_) => true,
            _ => false,
        };
        (known && self.is_whole_use(&core, &held)).then_some((core, held, method))
    }

    /// Whether `core` unwraps no more than the answer of the call itself. The value behind a lock, or in
    /// a message, can be an `Option` that the code unwraps next.
    fn is_whole_use(&self, core: &Core<'t>, held: &Held) -> bool {
        match held {
            Held::Shared(at) => match self.shared[*at].kind {
                Kind::Lock { waits: true } => !core.unwrapped,
                Kind::Lock { waits: false } | Kind::Atomic => !core.awaited,
                Kind::Channel { .. } => false,
            },
            _ => true,
        }
    }

    /// The largest expressions in `node` that use a shared value once.
    pub(super) fn uses(&self, node: Node<'t>) -> Vec<Node<'t>> {
        let mut found = Vec::new();
        if let Some((core, ..)) = self.used(node) {
            found.push(node);
            let arguments = core.node.child_by_field_name("arguments");
            for given in arguments.map_or_else(Vec::new, children) {
                found.extend(self.uses(given));
            }
            return found;
        }
        for child in children(node) {
            found.extend(self.uses(child));
        }
        found
    }

    /// Whether another task can notice `node`, or `node` waits for one.
    pub(super) fn concerns(&self, node: Node<'t>) -> bool {
        !self.uses(node).is_empty()
            || any(node, &|node| {
                let scope = node
                    .child_by_field_name("function")
                    .and_then(|name| self.library(name))
                    .is_some_and(|path| path == "std::thread::scope");
                let end = node.kind() == "identifier"
                    && matches!(
                        self.find(self.of(node)),
                        Some(
                            Held::Handles(_)
                                | Held::Sender(..)
                                | Held::Receiver(..)
                                | Held::Scope(_)
                        )
                    );
                scope || end || self.started(node).is_some()
            })
    }

    /// The one use in `node`, when `node` always runs it and runs it before any other use.
    pub(super) fn single(&self, node: Node<'t>) -> Outcome<Option<Node<'t>>> {
        let uses = self.uses(node);
        let [only] = uses.as_slice() else {
            let Some(second) = uses.get(1) else {
                return Ok(None);
            };
            let what = "formal needs one lock, channel, atomic or join in a statement: write the second one in a `let` of its own";
            return Err(refused(*second, what));
        };
        let mut below = *only;
        while below != node
            && let Some(above) = below.parent()
        {
            let part = |name: &str| above.child_by_field_name(name) == Some(below);
            let sign = above
                .child_by_field_name("operator")
                .map(|sign| self.of(sign));
            let may_skip = matches!(above.kind(), "block" | "match_arm" | "closure_expression")
                || part("right") && matches!(sign, Some("&&" | "||"));
            if may_skip {
                return Err(self.unread(node));
            }
            below = above;
        }
        Ok(Some(*only))
    }

    /// `node` as code of `turn`. It starts a block when `node` uses a shared value.
    pub(super) fn step_value(&mut self, node: Node<'t>) -> Outcome<String> {
        self.start_joined(node)?;
        self.started_value(node)
    }

    /// `node` as code of `turn`, once each task that it waits for runs.
    pub(super) fn started_value(&mut self, node: Node<'t>) -> Outcome<String> {
        let Some(only) = self.single(node)? else {
            return self.rewrite(node);
        };
        let used = self.use_of(only)?;
        self.begin();
        if let Some(wait) = &used.wait {
            for early in self.before(node, only)? {
                self.write(&format!("let _ = ({early});"));
            }
            self.wait(wait);
        }
        self.rewrite(node)
    }

    /// The code in `node` that runs before the wait of `only` and can stop the program.
    fn before(&mut self, node: Node<'t>, only: Node<'t>) -> Outcome<Vec<String>> {
        let mut early = Vec::new();
        if let Some((core, Held::Sender(..), _)) = self.used(only) {
            let given = core.node.child_by_field_name("arguments");
            early.extend(given.map_or_else(Vec::new, children));
        }
        let mut below = only;
        while below != node
            && let Some(above) = below.parent()
        {
            let part = |name: &str| above.child_by_field_name(name);
            let changes = above.kind().contains("assignment");
            if changes {
                early.extend(part("right").filter(|_| part("left") == Some(below)));
            } else {
                let sides = children(above).into_iter();
                early.extend(sides.take_while(|side| *side != below));
            }
            below = above;
        }
        let mut found = Vec::new();
        for code in early {
            let kinds = [
                "binary_expression",
                "call_expression",
                "index_expression",
                "unary_expression",
                "macro_invocation",
            ];
            if !any(code, &|node| kinds.contains(&node.kind())) {
                continue;
            }
            let pure = ["len", "clone", "min", "max", "is_empty"];
            let changes = any(code, &|node| {
                let is_pure = |name: &str| {
                    pure.contains(&name)
                        || name.starts_with("wrapping_")
                        || name.starts_with("saturating_")
                };
                node.kind().contains("assignment")
                    || [
                        "macro_invocation",
                        "mutable_specifier",
                        "closure_expression",
                    ]
                    .contains(&node.kind())
                    || method(node, self.text).is_some_and(|(_, name, _)| !is_pure(name))
            });
            if changes {
                return Err(refused(
                    code,
                    "formal needs this value before the wait: write it in a `let` of its own",
                ));
            }
            found.push(self.rewrite(code)?);
        }
        Ok(found)
    }

    /// Whether the code around the lock `node` only reads or changes the value behind it.
    fn is_opened(&self, node: Node<'t>) -> bool {
        let mut below = node;
        while let Some(above) = below.parent() {
            match above.kind() {
                "parenthesized_expression" => below = above,
                "unary_expression" => return self.of(above).starts_with('*'),
                "field_expression" => return above.child_by_field_name("value") == Some(below),
                _ => return false,
            }
        }
        false
    }

    /// The lock that `node` takes, when it is nothing but that.
    pub(super) fn lock_of(&self, node: Node<'t>) -> Option<usize> {
        let (core, Held::Shared(at), "lock") = self.used(node)? else {
            return None;
        };
        let is_lock = matches!(self.shared[at].kind, Kind::Lock { .. });
        (is_lock && (core.unwrapped || core.awaited)).then_some(at)
    }

    /// Starts each task that `node` waits for at once, as in `thread::spawn(..).join()`.
    pub(super) fn start_joined(&mut self, node: Node<'t>) -> Outcome<()> {
        if self.started(node).is_some() {
            let above = node.parent().map_or("", |above| above.kind());
            if ["field_expression", "await_expression"].contains(&above) {
                let task = self.start(node)?;
                self.scope.push((self.of(node), Held::Handle(task)));
            }
            return Ok(());
        }
        children(node)
            .into_iter()
            .try_for_each(|child| self.start_joined(child))
    }

    pub(super) fn use_of(&mut self, node: Node<'t>) -> Outcome<Use> {
        let (core, held, method) = self.used(node).ok_or_else(|| self.unread(node))?;
        let blocks = matches!(held, Held::Handle(_) | Held::Receiver(..)) || self.is_bounded(&held);
        if self.asynchronous && blocks && !core.awaited {
            return Err(refused(
                node,
                "formal does not follow a wait that stops the thread of an async task",
            ));
        }
        let arguments = core.node.child_by_field_name("arguments");
        let given = arguments.map_or_else(Vec::new, children);
        match held {
            Held::Shared(at) if matches!(self.shared[at].kind, Kind::Lock { .. }) => {
                if method != "lock" || !(core.unwrapped || core.awaited) {
                    return Err(self.unread(node));
                }
                let field = &self.shared[at].field;
                Ok(Use {
                    wait: Some(format!("{S}.{field}_held != 0")),
                    value: format!("{S}.{field}"),
                })
            }
            Held::Shared(at) => {
                let mut used = self.atomic(node, at, method, &given)?;
                if core.unwrapped {
                    used.value.push_str(".unwrap()");
                }
                Ok(used)
            }
            Held::Sender(at, _) => self.sent(node, at, &core, (method, &given)),
            Held::Receiver(at, _) => {
                if method != "recv" || !(core.unwrapped || core.awaited) {
                    return Err(self.unread(node));
                }
                let (wait, value) = self.received(at);
                let end = if core.unwrapped { ".unwrap()" } else { "" };
                Ok(Use {
                    wait: Some(wait),
                    value: format!("{value}{end}"),
                })
            }
            Held::Handle(task) if method == "join" && core.unwrapped => {
                let out = format!("out_{task}");
                let answers = self.fields.iter().any(|(field, _)| *field == out);
                let value = if answers {
                    format!("{S}.{out}.unwrap()")
                } else {
                    "()".to_string()
                };
                Ok(Use {
                    wait: Some(format!("{S}.at_{task} != {ENDED}")),
                    value,
                })
            }
            _ => Err(self.unread(node)),
        }
    }

    fn is_bounded(&self, held: &Held) -> bool {
        let Held::Sender(at, _) = held else {
            return false;
        };
        matches!(&self.shared[*at].kind, Kind::Channel { most: Some(_) })
    }

    /// The test that keeps a receiver waiting, and the next message, or `None` when the channel is
    /// closed and empty.
    pub(super) fn received(&self, at: usize) -> (String, String) {
        let field = &self.shared[at].field;
        (
            format!("{S}.{field}.is_empty() && {S}.{field}_senders > 0"),
            format!(
                "(if {S}.{field}.is_empty() {{ None }} else {{ Some({S}.{field}.remove(0)) }})"
            ),
        )
    }

    fn sent(
        &mut self,
        node: Node<'t>,
        at: usize,
        core: &super::uses::Core<'t>,
        (method, given): (&str, &[Node<'t>]),
    ) -> Outcome<Use> {
        let ([value], "send", true) = (given, method, core.unwrapped) else {
            return Err(self.unread(node));
        };
        let ty = self.type_of(*value);
        if self.shared[at].ty.is_empty()
            && let Some(ty) = ty
        {
            self.shared[at].ty = ty;
        }
        let text = self.rewrite(*value)?;
        let shared = &self.shared[at];
        let field = &shared.field;
        let Kind::Channel { most } = &shared.kind else {
            return Err(self.unread(node));
        };
        let wait = most
            .as_ref()
            .map(|most| format!("{S}.{field}_open && {S}.{field}.len() >= {most}"));
        Ok(Use {
            wait,
            value: format!("{{ if !{S}.{field}_open {{ panic!() }} {S}.{field}.push({text}); }}"),
        })
    }

    fn atomic(
        &mut self,
        node: Node<'t>,
        at: usize,
        method: &str,
        given: &[Node<'t>],
    ) -> Outcome<Use> {
        let is_order = |node: &Node<'t>| {
            let name = self.of(*node).rsplit("::").next().unwrap_or_default();
            ["Relaxed", "Acquire", "Release", "AcqRel", "SeqCst"].contains(&name)
        };
        let weak = given
            .iter()
            .any(|node| is_order(node) && !self.of(*node).ends_with("SeqCst"));
        let given: Vec<Node<'t>> = given
            .iter()
            .filter(|node| !is_order(node))
            .copied()
            .collect();
        if weak {
            self.weak = Some(node);
        }
        let field = format!("{S}.{}", self.shared[at].field);
        let texts: Vec<String> = given
            .iter()
            .map(|node| self.rewrite(*node))
            .collect::<Outcome<_>>()?;
        let first = texts.first().map_or("", String::as_str);
        let changed = |new: &str| {
            format!("{{ let by_ = ({first}); let old_ = {field}; {field} = {new}; old_ }}")
        };
        let value = match (method, texts.as_slice()) {
            ("load", []) => field,
            ("store", [new]) => format!("{{ {field} = ({new}); }}"),
            ("swap", [_]) => changed("by_"),
            ("fetch_add", [_]) => changed("old_.wrapping_add(by_)"),
            ("fetch_sub", [_]) => changed("old_.wrapping_sub(by_)"),
            ("fetch_max", [_]) => changed("old_.max(by_)"),
            ("fetch_min", [_]) => changed("old_.min(by_)"),
            ("fetch_and", [_]) => changed("old_ & by_"),
            ("fetch_or", [_]) => changed("old_ | by_"),
            ("fetch_xor", [_]) => changed("old_ ^ by_"),
            ("compare_exchange", [from, to]) => format!(
                "{{ let from_ = ({from}); let to_ = ({to}); let old_ = {field}; if old_ == from_ {{ {field} = to_; Ok(old_) }} else {{ Err(old_) }} }}"
            ),
            _ => return Err(self.unread(node)),
        };
        Ok(Use { wait: None, value })
    }

    pub(super) fn known_type(&self, node: Node<'t>) -> Option<String> {
        let node = plain(node);
        if node.kind() == "identifier" {
            return match self.find(self.of(node))? {
                Held::Local(_, ty) | Held::Number(_, ty) => Some(ty.clone()),
                Held::Guard(at) => Some(format!("__carried_{at}")),
                _ => None,
            };
        }
        let (core, held, method) = self.used(node)?;
        match held {
            Held::Shared(at) => {
                let ty = format!("__carried_{at}");
                match method {
                    "store" => Some("()".to_string()),
                    "compare_exchange" if !core.unwrapped => Some(format!("Result<{ty}, {ty}>")),
                    _ => Some(ty),
                }
            }
            Held::Sender(..) => Some("()".to_string()),
            Held::Receiver(at, _) => Some(if core.unwrapped {
                format!("__carried_{at}")
            } else {
                format!("Option<__carried_{at}>")
            }),
            Held::Handle(task) => {
                let out = format!("out_{task}");
                let mut fields = self.fields.iter();
                let found = fields.find(|(field, _)| *field == out);
                if found.is_none() && self.untyped.contains(&task) {
                    return None;
                }
                let ty = found.and_then(|(_, ty)| ty.strip_prefix("Option<")?.strip_suffix('>'));
                Some(ty.unwrap_or("()").to_string())
            }
            _ => None,
        }
    }

    /// `node` with each name of the task written as a field of the state.
    pub(super) fn rewrite(&mut self, node: Node<'t>) -> Outcome<String> {
        match node.kind() {
            "return_expression" | "try_expression" => return Err(self.unread(node)),
            "scoped_identifier" => return Ok(self.of(node).to_string()),
            "string_literal" | "raw_string_literal" => {
                let text = self.of(node);
                let named = |word: &str| self.find(word).is_some();
                let mut inside = text.split('{').skip(1);
                let is_name = |letter: char| letter.is_alphanumeric() || letter == '_';
                if inside
                    .any(|part| named(part.split(|letter| !is_name(letter)).next().unwrap_or("")))
                {
                    return Err(self.unread(node));
                }
                return Ok(text.to_string());
            }
            "identifier" | "shorthand_field_identifier" => return self.renamed(node),
            _ => {}
        }
        if self.used(node).is_some() {
            if self.lock_of(node).is_some() && !self.is_opened(node) {
                return Err(self.unread(node));
            }
            return Ok(self.use_of(node)?.value);
        }
        let prints = ["print!", "println!", "eprint!", "eprintln!"];
        if node.kind() == "macro_invocation"
            && prints.iter().any(|name| self.of(node).starts_with(name))
        {
            return Err(self.unread(node));
        }
        if node.kind() == "await_expression" {
            return Err(self.unread(node));
        }
        if node.kind() == "unary_expression"
            && self.of(node).starts_with('*')
            && let Some(inner) = node.named_child(0)
        {
            let inner = plain(inner);
            if let Some(Held::Guard(at)) = self.find(self.of(inner)) {
                return Ok(format!("{S}.{}", self.shared[*at].field));
            }
            if let Some((_, Held::Shared(_), "lock")) = self.used(inner) {
                return Ok(self.use_of(inner)?.value);
            }
        }
        let mut text = String::new();
        let mut from = node.start_byte();
        let mut cursor = node.walk();
        let all: Vec<Node<'t>> = node.children(&mut cursor).collect();
        for child in all {
            text.push_str(&self.text[from..child.start_byte()]);
            from = child.end_byte();
            let owner = node.kind() == "field_expression"
                && node.child_by_field_name("value") == Some(child);
            match self.find(self.of(child)) {
                Some(Held::Guard(at)) if owner => {
                    let _ = write!(text, "{S}.{}", self.shared[*at].field);
                }
                _ if child.is_extra() => {}
                _ => text.push_str(&self.rewrite(child)?),
            }
        }
        text.push_str(&self.text[from..node.end_byte()]);
        Ok(text)
    }

    fn renamed(&self, node: Node<'t>) -> Outcome<String> {
        let name = self.of(node);
        let before = self.text[..node.start_byte()].trim_end();
        let after = before.ends_with('.') && !before.ends_with("..");
        let Some(held) = self.find(name).filter(|_| !after) else {
            return Ok(name.to_string());
        };
        let mut below = node;
        while let Some(above) = below.parent() {
            let field = |field: &str| above.child_by_field_name(field) == Some(below);
            if field("pattern") || field("parameters") {
                let what = format!("formal needs another name for this inner `{name}`");
                return Err(refused(node, what));
            }
            if matches!(above.kind(), "block" | "function_item") {
                break;
            }
            below = above;
        }
        match held {
            Held::Local(field, _) if node.kind() == "identifier" => Ok(format!("{S}.{field}")),
            Held::Local(field, _) => Ok(format!("{name}: {S}.{field}")),
            Held::Number(text, _) => Ok(text.clone()),
            _ => Err(self.unread(node)),
        }
    }
}
