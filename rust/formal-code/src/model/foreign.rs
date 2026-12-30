//! The parts of a model that stand for what no file here holds.

use std::{
    collections::{
        HashMap,
        HashSet,
    },
    fmt::Write as _,
};

use tree_sitter::Node;

use super::{
    Refusal,
    borrows::any_in,
    lean::{
        marked_apart,
        typed,
    },
    loose::Loose,
    outside::{
        STATE,
        WITH,
    },
    shared::mentioned,
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        refusal,
    },
    types::{
        Type,
        Types,
        projection,
        width_of,
    },
};

/// The methods whose answer holds no reference to the value that they read.
const COUNTS: [&str; 6] = ["is_empty", "is_err", "is_none", "is_ok", "is_some", "len"];

#[derive(Clone)]
pub(super) struct Call<'t> {
    pub(super) node: Node<'t>,
    pub(super) whole: String,
    pub(super) name: String,
    pub(super) takes: Vec<Type>,
    pub(super) gives: Type,
    pub(super) stops: bool,
    pub(super) changes: usize,
    /// The changed values that keep no reference to another changed one, by place.
    pub(super) fixed: Vec<usize>,
    /// Whether the last part of the answer is what the function around it returns at once.
    pub(super) leaves: bool,
    /// Whether the code after the call shows that the answer keeps no reference to a changed value.
    pub(super) free: bool,
    /// The changed values that the answer can still change.
    pub(super) loose: Option<Vec<Loose>>,
    /// The variables that the code changes if they are references.
    pub(super) passes: Vec<(&'t str, Type)>,
}

#[derive(Clone, PartialEq)]
pub(super) struct Foreign {
    whole: String,
    pub(super) name: String,
    takes: Vec<Type>,
    gives: Type,
    stops: bool,
}

impl Foreign {
    pub(super) fn with_types(&self, change: &mut dyn FnMut(&Type) -> Type) -> Foreign {
        Foreign {
            takes: self.takes.iter().map(&mut *change).collect(),
            gives: change(&self.gives),
            ..self.clone()
        }
    }

    fn render(&self, sources: &HashMap<String, String>) -> String {
        let name = &self.name;
        let mut heads = format!("(n : {STATE})");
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
            "/-- What {} answers{stops}. Nothing here says how. `n` counts the calls. {} -/\n",
            spoken(&self.whole),
            gap(sources.get(&self.whole).unwrap_or(&self.whole))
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
                "{doc}opaque {name}.any {heads} : {gives}\n\ndef {name} {heads} : {gives} := {kept}\n\n"
            ),
            None => format!("{doc}opaque {name} {heads} : {gives}\n\n"),
        }
    }
}

pub(super) fn plain(text: &str) -> String {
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
        _ => format!("(if {} then {value} else default)", ty.fits(value, depth)?),
    })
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

/// The line of a doc comment that says which code an unknown part stands for.
pub(super) fn gap(code: &str) -> String {
    let code = code.split_whitespace().collect::<Vec<_>>().join(" ");
    commented(&format!("gap: {code}"))
}

pub(super) fn functions(found: &[Foreign], sources: &HashMap<String, String>) -> String {
    found.iter().map(|held| held.render(sources)).collect()
}

/// The types of the library that own what they hold.
const OWNED: [&str; 16] = [
    "Child",
    "CString",
    "Duration",
    "ExitStatus",
    "File",
    "Instant",
    "IpAddr",
    "Ipv4Addr",
    "Ipv6Addr",
    "OsString",
    "PathBuf",
    "SocketAddr",
    "SystemTime",
    "TcpListener",
    "TcpStream",
    "UdpSocket",
];

impl<'t> Translator<'_, 't> {
    fn blame_around(&mut self, node: Node<'t>, why: &Refusal) {
        self.blame_from(node.parent(), why);
    }

    /// The first code that computes with a part of `gives` whose type is still unknown.
    fn computed_with(&self, gives: &Type) -> Option<Node<'t>> {
        let mut left = Vec::new();
        self.types.unknowns(gives, &mut left);
        let mut numbered = self.numbered.iter();
        let found = numbered.find(|(_, ty)| {
            let mut part = Vec::new();
            self.types.unknowns(ty, &mut part);
            part.iter().any(|ty| left.contains(ty))
        });
        found.map(|(node, _)| *node)
    }

    fn blame_from(&mut self, mut above: Option<Node<'t>>, why: &Refusal) {
        while let Some(held) = above {
            let known = self.reach.blanks.borrow().contains_key(&held.id());
            if held.kind() == "function_item" {
                return;
            }
            if !known && (held.kind().contains("expression") || held.kind() == "let_declaration") {
                self.blamed = Some((self.first_part(held), why.clone()));
                return;
            }
            above = held.parent();
        }
    }

    /// Gives an unknown type to each value of an open model whose type no code tells, then names
    /// each unknown answer. The numbers say how many answers, types and marked types came before
    /// this function.
    pub(super) fn settle_rest(
        &mut self,
        name: &str,
        (answers, types, marked): (usize, usize, usize),
        lines: &mut [(usize, String)],
    ) -> Outcome<()> {
        if self.reach.open {
            self.settle_free(name, answers, types, marked);
        }
        self.name_answers(answers, lines)
    }

    /// Whether the statement around `node` throws its answer away.
    pub(super) fn is_thrown_away(&self, node: Node<'t>) -> bool {
        let mut below = node;
        while let Some(above) = below.parent() {
            let part = |name: &str| above.child_by_field_name(name);
            match above.kind() {
                "try_expression"
                | "await_expression"
                | "parenthesized_expression"
                | "match_block"
                | "else_clause" => {}
                "field_expression" | "match_arm" if part("value") == Some(below) => {}
                "call_expression" if part("function") == Some(below) => {
                    let name = below.child_by_field_name("field");
                    if name.is_some_and(|name| COUNTS.contains(&self.syntax.text(name))) {
                        return true;
                    }
                    let given = part("arguments").map_or_else(Vec::new, Syntax::children);
                    if !given
                        .into_iter()
                        .all(|given| self.is_apart_from_locals(given))
                    {
                        return false;
                    }
                }
                "match_expression" if part("value") != Some(below) => {}
                "if_expression" if part("condition") != Some(below) => {}
                "block" if Syntax::children(above).last() == Some(&below) => {}
                "expression_statement" => return self.syntax.text(above).ends_with(';'),
                "let_declaration" => {
                    return part("pattern").is_some_and(|held| self.syntax.text(held) == "_");
                }
                _ => return false,
            }
            below = above;
        }
        false
    }

    /// Whether `node`, which a call receives, is a closure or a value that names no local and writes
    /// nothing.
    fn is_apart_from_locals(&self, node: Node<'t>) -> bool {
        let writes = |node: Node<'t>| {
            matches!(
                node.kind(),
                "assignment_expression" | "compound_assignment_expr" | "mutable_specifier"
            )
        };
        if any_in(node, &writes) {
            return false;
        }
        let mut words = HashSet::new();
        mentioned(self.syntax, node, &mut words);
        words.into_iter().all(|word| self.find(word).is_none())
    }

    /// Whether a value of the type `ty` gives no way to change another value.
    pub(super) fn is_plain(&self, ty: &Type) -> bool {
        !self.owned_as_plain(&self.types.head(ty)).is_linked()
    }

    /// `ty` with a plain type in the place of each type that cannot hold a reference to a local: a
    /// type of the code without a lifetime, and an owned type of the library. Code that is `unsafe`
    /// can go around this with a pointer.
    fn without_owned(&self, ty: &Type, node: Node<'t>) -> Type {
        if self.is_risky(node) {
            return ty.clone();
        }
        self.owned_as_plain(ty)
    }

    /// Whether the function around `node` holds `unsafe` code.
    pub(super) fn is_risky(&self, node: Node<'t>) -> bool {
        let mut around = std::iter::successors(Some(node), Node::parent);
        let function = around.find(|node| node.kind() == "function_item");
        let name = function.and_then(|function| function.child_by_field_name("name"));
        name.is_none_or(|name| self.reach.risky.contains(self.syntax.text(name)))
    }

    fn owned_as_plain(&self, ty: &Type) -> Type {
        let owned = match ty {
            Type::Outside(name) => self.is_owned_by_library(name),
            Type::Shape(shape) => {
                shape.arguments.is_empty() && self.has_no_lifetime(&shape.name, &mut Vec::new())
            }
            _ => false,
        };
        if owned {
            return Type::Bool;
        }
        let parts = ty.with_parts(&mut |part| Some(self.owned_as_plain(part)));
        parts.unwrap_or_else(|| ty.clone())
    }

    fn is_owned_by_library(&self, name: &str) -> bool {
        let mut types = self.outer_types.iter();
        let whole = types.find(|(held, _)| held == name).map(|(_, whole)| whole);
        let Some(whole) = whole else {
            return false;
        };
        let mut makers = ["::from()", "::new()", "::now()"].iter();
        let made = makers.find_map(|maker| whole.strip_suffix(maker));
        let whole = made.unwrap_or(whole);
        let path = if whole.contains("::") {
            Some(whole.to_string())
        } else {
            self.syntax.imported(&self.from, whole)
        };
        path.is_some_and(|path| {
            let (first, last) = (path.split("::").next(), path.rsplit("::").next());
            let mut roots = self.syntax.language.standard.iter();
            roots.any(|root| Some(root.as_str()) == first)
                && last.is_some_and(|last| OWNED.contains(&last))
        })
    }

    /// Whether no value of the type `name` of the code can hold a reference to a local.
    pub(super) fn holds_no_reference(&self, name: &str) -> bool {
        let kinds = ["record", "choice"].iter();
        let mut found = kinds.flat_map(|kind| self.syntax.named(kind, name));
        found.all(|own| own.child_by_field_name("type_parameters").is_none())
            && self.has_no_lifetime(name, &mut Vec::new())
    }

    /// Whether the declaration of `name`, and that of each type of the code it holds, has neither a
    /// lifetime nor a pointer. Lifetimes come first after the name, and formal reads the code
    /// with blanks in their place.
    pub(super) fn has_no_lifetime(&self, name: &str, seen: &mut Vec<String>) -> bool {
        if seen.iter().any(|held| held == name) {
            return true;
        }
        seen.push(name.to_string());
        let home = self.homes.get(name);
        let kinds = ["record", "choice"].iter();
        let mut found = kinds.flat_map(|kind| self.syntax.named(kind, name));
        let Some(own) = found.find(|own| Some(&own.id()) == home) else {
            return false;
        };
        let text = self.syntax.text(own);
        let Some(called) = own.child_by_field_name("name") else {
            return false;
        };
        let after = &text[called.end_byte() - own.start_byte()..];
        let head = after.split(['{', '(', ';']).next().unwrap_or(after);
        let plain = head.strip_prefix('<').map_or_else(
            || ["", " "].contains(&head),
            |inner| inner.starts_with(char::is_alphabetic),
        );
        if !plain || holds_pointer(text) {
            return false;
        }
        let words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
        let mut inner = words.filter(|word| *word != name && self.homes.contains_key(*word));
        inner.all(|word| self.has_no_lifetime(word, seen))
    }

    /// Whether a type of the code that `text` names, or one that such a type holds, has a pointer.
    pub(super) fn names_pointer(&self, text: &str, seen: &mut Vec<String>) -> bool {
        if holds_pointer(text) {
            return true;
        }
        let words = text.split(|letter: char| !letter.is_alphanumeric() && letter != '_');
        let mut homes = words.filter(|word| self.homes.contains_key(*word));
        homes.any(|word| {
            if seen.iter().any(|held| held == word) {
                return false;
            }
            seen.push(word.to_string());
            let kinds = ["record", "choice"].iter();
            let mut found = kinds.flat_map(|kind| self.syntax.named(kind, word));
            found.any(|own| self.names_pointer(self.syntax.text(own), seen))
        })
    }

    fn settle_free(&mut self, name: &str, answers: usize, types: usize, marked: usize) {
        let mut held: Vec<Type> = self.marked[marked..].to_vec();
        held.extend(
            self.answers[answers..]
                .iter()
                .flat_map(|call| call.takes.clone()),
        );
        for ty in held {
            let mut left = Vec::new();
            self.types.unknowns(&ty, &mut left);
            left.retain(|ty| !self.types.is_number(ty) && Types::is_since(ty, types));
            for part in left {
                let order = self.outer_types.len();
                let unknown = self.unnamed_answer(name, order);
                self.types.unify(&part, &unknown);
            }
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
                let named = self.reach.unnumbered.borrow_mut().insert(node.id());
                if !named {
                    self.leaves_width_open(&gives, node)?;
                }
                let why = refusal(
                    node,
                    "formal cannot tell the type of the answer of code outside the file",
                );
                match self.computed_with(&gives) {
                    _ if named => {}
                    Some(held) => self.blame_from(Some(held), &why),
                    None => self.blame_around(node, &why),
                }
                return Err(why);
            }
        }
        Ok(())
    }

    /// Reads again each number of the code that has the same type as a part of `gives`, as a value whose
    /// type the code outside the file decides.
    fn leaves_width_open(&self, gives: &Type, node: Node<'t>) -> Outcome<()> {
        let mut left = Vec::new();
        self.types.unknowns(gives, &mut left);
        let mut asked = self.reach.unsized_numbers.borrow_mut();
        let known = asked.len();
        for (literal, ty) in self.literals.iter() {
            if left.contains(&self.types.head(ty)) {
                asked.insert(literal.id());
            }
        }
        if asked.len() > known {
            return Err(refusal(
                node,
                "code outside the file decides the type of a number",
            ));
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

    fn name_answers(&mut self, from: usize, lines: &mut [(usize, String)]) -> Outcome<()> {
        let here = self.open.last();
        let repeats = here.is_some_and(|name| self.recursive.contains(name));
        for (at, call) in self.answers.split_off(from).into_iter().enumerate() {
            let settled = |ty: &Type| {
                self.types
                    .settled(ty, self.integer)
                    .ok_or_else(|| refusal(call.node, "formal cannot tell the type of each value"))
            };
            let gives = settled(&call.gives)?;
            let takes = call.takes.iter().map(settled).collect::<Outcome<_>>()?;
            let lost = refusal(
                call.node,
                "code that formal cannot translate can change a value through a reference",
            );
            self.keeps_track(&call, &lost)?;
            let lending = self.is_lending(call.node);
            let named_later = self.is_named_later(&call.whole);
            let held = match gives.clone() {
                Type::Tuple(mut parts) if named_later && call.changes > 0 => {
                    parts[0] = Type::Outside("".into());
                    self.without_owned(&Type::Tuple(parts), call.node)
                }
                _ if named_later => Type::Outside("".into()),
                _ => self.without_owned(&gives, call.node),
            };
            let (mut goes_on, early) = held.without_early(call.leaves);
            if call.free || self.is_thrown_away(call.node) || self.is_counted(call.node) {
                goes_on = goes_on.without_answers(call.changes);
            }
            let apart = self.apart.borrow().contains(&call.node.id());
            let linked = !apart && goes_on.can_link(call.changes, &call.fixed)
                || goes_on.can_hold(call.changes) && lending
                || call.leaves && lending;
            self.keeps |= linked || call.changes > 0 && early.is_some_and(Type::is_linked);
            if linked && (repeats || !self.is_final(call.node)) {
                let why = refusal(
                    call.node,
                    "code that formal cannot translate can keep a reference to what it changes",
                );
                if repeats || !self.is_loose(call.loose.as_deref(), &why)? {
                    self.is_at(call.node);
                    self.blame_around(call.node, &why);
                    return Err(why);
                }
            }
            let mut found = Foreign {
                whole: call.whole,
                name: typed(&call.name),
                takes,
                gives,
                stops: call.stops,
            };
            if self.is_function_here(&found.name) {
                marked_apart(&mut found.name);
            }
            while self
                .foreigners
                .iter()
                .any(|held| held.name == found.name && *held != found)
                || self.outer_types.iter().any(|(name, _)| *name == found.name)
            {
                marked_apart(&mut found.name);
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

fn holds_pointer(text: &str) -> bool {
    let pointers = ["*mut", "*const", "NonNull", "AtomicPtr"];
    pointers.iter().any(|word| text.contains(word))
}
