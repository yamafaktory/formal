//! The translation of the forms of a function into the lines of a Lean `do` block.

use std::{
    cell::RefCell,
    collections::{
        HashMap,
        HashSet,
    },
    rc::Rc,
};

use tree_sitter::Node;

use super::{
    ABSENT,
    Refusal,
    foreign::{
        Call,
        Foreign,
    },
    given::{
        Given,
        Puts,
    },
    holes::Hole,
    labels::Slot,
    lean::{
        Definition,
        Table,
        Unknown,
        spec,
    },
    lent::Done,
    lists::Owed,
    locks::{
        Guard,
        Lock,
    },
    modules::Module,
    outside::Reach,
    passed::Kept,
    places::Place,
    syntax::{
        Form,
        Syntax,
    },
    through::Reference,
    together::Together,
    types::{
        Type,
        Types,
        width_of,
    },
};

pub(super) type Outcome<T> = Result<T, Refusal>;

#[derive(Clone)]
pub(super) struct Value {
    pub(super) text: String,
    pub(super) ty: Type,
}

pub(super) struct Signature<'t> {
    pub(super) parameters: Vec<(&'t str, Option<Type>)>,
    pub(super) result: Option<Type>,
    pub(super) body: Node<'t>,
}

#[derive(Clone)]
pub(super) struct Frame<'t> {
    pub(super) lines: Together<Vec<(usize, String)>>,
    pub(super) depth: usize,
    pub(super) scope: Vec<Held<'t>>,
    pub(super) covered: Vec<String>,
    pub(super) function: usize,
    pub(super) closure: usize,
    /// The body of the closure that the code here holds in the place of a call.
    pub(super) held_body: usize,
    pub(super) result: Type,
    pub(super) loops: usize,
    /// Whether the code here is the body of a closure that a call holds in its place.
    pub(super) inlined: bool,
    pub(super) labels: Vec<Option<(&'t str, String)>>,
    pub(super) slots: Vec<Slot>,
    pub(super) switched: bool,
    pub(super) owner: Option<Type>,
    pub(super) locals: Vec<&'t str>,
    pub(super) changed: Vec<&'t str>,
    pub(super) results: Vec<&'t str>,
    pub(super) owed: Vec<Owed<'t>>,
    pub(super) lent: Vec<&'t str>,
    /// The captured values that the functions given to this one change.
    pub(super) carried: Vec<String>,
    pub(super) running: Option<Rc<Done>>,
    pub(super) references: Vec<Reference<'t>>,
    pub(super) pointers: Vec<(String, Reference<'t>)>,
    pub(super) guards: Vec<Guard>,
}

/// A generic function, with the types that its parameters stand for.
type Instance<'t> = (usize, Vec<(&'t str, Type)>);

#[derive(Clone)]
pub(super) struct Translator<'s, 't> {
    pub(super) syntax: &'s Syntax<'t>,
    pub(super) language: &'s Form<'t>,
    pub(super) integer: &'static str,
    pub(super) types: Types,
    pub(super) marked: Together<Vec<Type>>,
    /// The code that needs a type of `marked`, by its place there.
    pub(super) needing: Together<HashMap<usize, usize>>,
    pub(super) fresh: usize,
    pub(super) position: Option<i128>,
    pub(super) open: Vec<String>,
    pub(super) shapes: Together<Vec<(String, Type)>>,
    pub(super) done: Together<Vec<Rc<Done>>>,
    pub(super) from: Module,
    pub(super) homes: Together<HashMap<String, usize>>,
    pub(super) extending: Together<Vec<(usize, Node<'t>)>>,
    pub(super) new: Together<Vec<usize>>,
    pub(super) read: Together<Vec<i128>>,
    pub(super) texts: Together<Vec<String>>,
    pub(super) definitions: Together<Vec<Definition>>,
    pub(super) tables: Together<Vec<Table>>,
    pub(super) awaited: Together<Vec<usize>>,
    pub(super) reach: Reach,
    pub(super) given: Together<HashMap<usize, Value>>,
    pub(super) aims: Together<HashMap<usize, Type>>,
    pub(super) unsized_ones: Together<Vec<String>>,
    pub(super) blamed: Option<(usize, Refusal)>,
    /// The call whose answer the code around it changes.
    pub(super) giving: Option<usize>,
    /// Where the next call puts the captured values that it changes, by their places.
    pub(super) carrying: Vec<(usize, String)>,
    /// The functions that put a value where a call refers to, by that call.
    pub(super) puts: Together<HashMap<usize, Puts>>,
    pub(super) given_now: Option<Given<'t>>,
    /// The places that calls gave when the code read their answers, by those calls.
    pub(super) kept: Together<HashMap<usize, Place<'t>>>,
    /// The types that the code reads or changes at each `*`.
    pub(super) stars: Together<HashMap<usize, Vec<Type>>>,
    /// The places that receivers stand for through a `deref_mut` of the code.
    pub(super) given_at: Together<HashMap<usize, Place<'t>>>,
    pub(super) calling: Together<Vec<usize>>,
    pub(super) keeps: bool,
    pub(super) listed: Together<Vec<usize>>,
    pub(super) links: Rc<RefCell<HashMap<usize, bool>>>,
    /// The calls whose declared answer cannot change another value.
    pub(super) plain: Rc<RefCell<HashSet<usize>>>,
    /// The calls of the library that keep no reference to what they get.
    pub(super) apart: Rc<RefCell<HashSet<usize>>>,
    pub(super) hopeless: Together<HashMap<(usize, usize, usize), Refusal>>,
    pub(super) answers: Together<Vec<Call<'t>>>,
    pub(super) foreigners: Together<Vec<Foreign>>,
    pub(super) holes: Together<Vec<Hole>>,
    /// The locks that the code names so far.
    pub(super) locks: Together<Vec<Lock<'t>>>,
    /// The types of the locks that the code takes to write, each with the type of what it holds.
    pub(super) taken: Together<Vec<(Type, Type)>>,
    pub(super) outer_types: Together<Vec<(String, String)>>,
    pub(super) generics: Vec<(&'t str, Type)>,
    pub(super) recursive: Together<Vec<String>>,
    /// The code that computes with a value of an unknown type, which must then be a number.
    pub(super) numbered: Together<Vec<(Node<'t>, Type)>>,
    /// The numbers in the code that do not say their type.
    pub(super) literals: Together<Vec<(Node<'t>, Type)>>,
    /// The parameters of the callbacks around the code, each with the call that gives it and its place.
    pub(super) handed: Together<Vec<(String, usize, Type)>>,
    pub(super) instances: Together<Vec<Instance<'t>>>,
    pub(super) chosen: Together<Vec<String>>,
    pub(super) copies: Together<Vec<super::generic::Copy<'t>>>,
    pub(super) dropping: Vec<&'t str>,
    pub(super) unlike: Together<Vec<(Node<'t>, String, String)>>,
    pub(super) bodies: Together<Vec<Node<'t>>>,
    pub(super) closures: Together<Vec<Kept<'t>>>,
    pub(super) frame: Frame<'t>,
}

#[derive(Clone)]
pub(super) struct Held<'t> {
    pub(super) name: &'t str,
    pub(super) ty: Type,
    pub(super) text: String,
    pub(super) fixed: bool,
}

pub(super) type Way<'a, 's, 't> =
    &'a mut dyn FnMut(&mut Translator<'s, 't>) -> Outcome<Option<Value>>;

impl<'t> Frame<'t> {
    pub(super) fn new(scope: Vec<Held<'t>>, result: Type) -> Self {
        Self {
            lines: Together::default(),
            depth: 0,
            scope,
            covered: Vec::new(),
            function: 0,
            closure: 0,
            held_body: 0,
            result,
            loops: 0,
            inlined: false,
            labels: Vec::new(),
            slots: Vec::new(),
            switched: false,
            owner: None,
            locals: Vec::new(),
            changed: Vec::new(),
            results: Vec::new(),
            owed: Vec::new(),
            lent: Vec::new(),
            carried: Vec::new(),
            running: None,
            references: Vec::new(),
            pointers: Vec::new(),
            guards: Vec::new(),
        }
    }

    /// Exchanges what tells where a `return`, a `break` or a `continue` goes.
    pub(super) fn swap_exits(&mut self, other: &mut Self) {
        std::mem::swap(&mut self.result, &mut other.result);
        std::mem::swap(&mut self.results, &mut other.results);
        std::mem::swap(&mut self.inlined, &mut other.inlined);
        std::mem::swap(&mut self.loops, &mut other.loops);
        std::mem::swap(&mut self.labels, &mut other.labels);
        std::mem::swap(&mut self.slots, &mut other.slots);
    }
}

pub(super) const UNWRITTEN: &str = "fmt::Error";

pub(super) fn unwritten() -> Type {
    Type::Opaque(UNWRITTEN)
}

pub(super) fn wrote() -> Type {
    Type::Result(Box::new(Type::Unit), Box::new(unwritten()))
}

pub(super) const WRITTEN: &str = "(Lang.Result.ok () : Lang.Result Unit Unit)";

pub(super) const UNREAD: &str = "ParseIntError";

impl<'s, 't> Translator<'s, 't> {
    pub(super) fn new(syntax: &'s Syntax<'t>, reach: Reach) -> Outcome<Self> {
        let language = syntax.form(syntax.root).ok_or_else(|| Refusal {
            file: None,
            line: None,
            what: "formal could not parse the file".to_string(),
        })?;
        Ok(Self {
            syntax,
            language,
            integer: language.setting("integer").unwrap_or("int"),
            types: Types::default(),
            marked: Together::default(),
            needing: Together::default(),
            fresh: 0,
            position: None,
            open: Vec::new(),
            shapes: Together::default(),
            done: Together::default(),
            from: syntax.module_of(syntax.root),
            homes: Together::default(),
            extending: Together::default(),
            new: Together::default(),
            read: Together::default(),
            texts: Together::default(),
            definitions: Together::default(),
            tables: Together::default(),
            awaited: Together::default(),
            reach,
            given: Together::default(),
            aims: Together::default(),
            unsized_ones: Together::default(),
            blamed: None,
            giving: None,
            carrying: Vec::new(),
            puts: Together::default(),
            given_now: None,
            kept: Together::default(),
            stars: Together::default(),
            given_at: Together::default(),
            calling: Together::default(),
            keeps: false,
            listed: Together::default(),
            links: Rc::default(),
            plain: Rc::default(),
            apart: Rc::default(),
            hopeless: Together::default(),
            answers: Together::default(),
            foreigners: Together::default(),
            holes: Together::default(),
            locks: Together::default(),
            taken: Together::default(),
            outer_types: Together::default(),
            generics: Vec::new(),
            recursive: Together::default(),
            numbered: Together::default(),
            literals: Together::default(),
            handed: Together::default(),
            instances: Together::default(),
            chosen: Together::default(),
            copies: Together::default(),
            dropping: Vec::new(),
            unlike: Together::default(),
            bodies: Together::default(),
            closures: Together::default(),
            frame: Frame::new(Vec::new(), Type::Unit),
        })
    }

    pub(super) fn spec(
        mut self,
        file: &str,
        name: &str,
    ) -> (Outcome<String>, Option<(usize, Refusal)>) {
        self.dropping = self.dropping_types();
        let written = self.whole_spec(file, name);
        (written, self.blamed)
    }

    fn whole_spec(&mut self, file: &str, name: &str) -> Outcome<String> {
        let line = name.rsplit_once('@');
        let line = line.and_then(|(name, line)| Some((name, line.parse::<usize>().ok()?)));
        let (name, line) = line.map_or((name, None), |(name, line)| (name, Some(line)));
        let own = name.rsplit(['.', ':', '#']).next().unwrap_or(name);
        let above = name[..name.len() - own.len()].split(['.', ':', '#']);
        let above: Vec<&str> = above.filter(|word| !word.is_empty()).collect();
        let mut functions = self.syntax.named("function", own);
        functions.retain(|node| self.syntax.first(*node));
        functions.retain(|node| line.is_none_or(|line| node.start_position().row + 1 == line));
        let exact = |node: &Node<'t>| {
            let around = self.around_words(*node);
            above.iter().all(|word| {
                around
                    .iter()
                    .any(|held| held.split("::").any(|held| held == *word))
            })
        };
        let full = name.replace("::", ".").replace('#', ".");
        let whole = |node: &Node<'t>| self.spelled(*node, own) == full;
        let told = |node: &Node<'t>| {
            let held = self.spelled_apart(*node, own).replace("::", ".");
            held == full.split_whitespace().collect::<String>()
        };
        if functions.iter().any(told) {
            functions.retain(told);
        } else if functions.iter().any(whole) {
            functions.retain(whole);
        } else if functions.iter().any(exact) {
            functions.retain(exact);
        } else if let Some(owner) = above.last() {
            functions.retain(|node| {
                let held = self.owner(*node).map(|held| self.syntax.text(held));
                held.or(self.default_of(*node))
                    .is_none_or(|held| held == *owner)
            });
        }
        let [node] = functions.as_slice() else {
            let what = if functions.is_empty() {
                self.absent(self.syntax.root, own).map_or_else(
                    || {
                        let also = if self.syntax.root.has_error() {
                            ", and formal cannot parse all of the file"
                        } else {
                            ""
                        };
                        format!("{ABSENT} `{name}`{also}")
                    },
                    |why| format!("formal cannot translate `{name}`: {why}"),
                )
            } else {
                let names = self.names_apart(&functions, own);
                format!(
                    "the file has {} functions named `{own}`: {}",
                    functions.len(),
                    names.join(", ")
                )
            };
            return Err(Refusal {
                file: None,
                line: None,
                what,
            });
        };
        let whole = if self.is_for_unnamed(*node) {
            self.spelled_apart(*node, own)
        } else {
            self.whole(*node, own)
        };
        let called = self.syntax.text(self.name_of(*node)?);
        if let Some(why) = self.reach.gap.clone() {
            let entry = self.whole_gap(called, *node, why)?;
            self.definitions.push(entry);
        } else {
            self.function(called, *node, None)?;
        }
        self.no_own_meaning()?;
        let chosen = self.chosen.iter().map(|held| format!(", with {held}"));
        let chosen: String = chosen.collect();
        spec(
            &namespace(&whole),
            &format!("{file} {whole}{chosen}"),
            (&self.tables, &self.definitions),
            &Unknown {
                types: &self.outer_types,
                calls: &self.foreigners,
                holes: &self.holes,
                keeps: self.keeps,
                sources: &self.reach.sources.borrow(),
                keyed: &self.reach.keyed.borrow(),
                taken: &self.locks_taken(),
            },
            &self.shapes,
            &self.read,
            &self.texts,
        )
        .ok_or_else(|| refusal(*node, "formal translated nothing"))
    }

    /// Whether the code writes this function for a type that has no plain name, such as `&str`.
    fn is_for_unnamed(&self, function: Node<'t>) -> bool {
        let above = function.parent().and_then(|body| body.parent());
        let above = above.filter(|held| held.kind() == "impl_item");
        above.is_some_and(|held| {
            let ty = held.child_by_field_name("type");
            let unnamed = ty.is_some_and(|ty| {
                matches!(ty.kind(), "array_type" | "tuple_type" | "reference_type")
            });
            unnamed || self.syntax.form(held).is_none()
        })
    }

    /// A name for each of `functions` that no other one has.
    fn names_apart(&self, functions: &[Node<'t>], own: &str) -> Vec<String> {
        let twice =
            |names: &[String], name: &String| names.iter().filter(|held| *held == name).count() > 1;
        let names = functions.iter().map(|node| self.spelled(*node, own));
        let names: Vec<String> = names.collect();
        if !names.iter().any(|name| twice(&names, name)) {
            return names;
        }
        let names = functions.iter().map(|node| self.spelled_apart(*node, own));
        let names: Vec<String> = names.collect();
        let lined = names.iter().zip(functions).map(|(name, node)| {
            let line = node.start_position().row + 1;
            if twice(&names, name) {
                format!("{name}@{line}")
            } else {
                name.clone()
            }
        });
        lined.collect()
    }

    fn spelled_apart(&self, function: Node<'t>, name: &str) -> String {
        let mut around = std::iter::successors(function.parent(), Node::parent);
        let held = around.find(|node| node.kind() == "impl_item");
        let owner = held.and_then(|held| held.child_by_field_name("type"));
        let Some(owner) = owner.filter(|_| self.syntax.has_modules()) else {
            return self.spelled(function, name);
        };
        let held = held.and_then(|held| held.child_by_field_name("trait"));
        let plain = |node: Node<'t>| -> String {
            let text = self.syntax.text(node);
            let end = text.find('<').unwrap_or(text.len());
            let start = text[..end].rfind("::").map_or(0, |at| at + 2);
            text[start..].split_whitespace().collect()
        };
        match held {
            Some(held) => format!("{}.{}.{name}", plain(owner), plain(held)),
            None => format!("{}.{name}", plain(owner)),
        }
    }

    fn around_names(&self, function: Node<'t>) -> Vec<&'t str> {
        let words = self.around_parts(function);
        let last = words
            .into_iter()
            .map(|text| text.rsplit("::").next().unwrap_or(text));
        last.map(str::trim).collect()
    }

    fn around_words(&self, function: Node<'t>) -> Vec<&'t str> {
        let words = self.around_parts(function);
        let words = words.into_iter().flat_map(|text| text.split("::"));
        words.map(str::trim).collect()
    }

    fn around_parts(&self, function: Node<'t>) -> Vec<&'t str> {
        let mut names = Vec::new();
        let mut above = function.parent();
        while let Some(node) = above {
            if let Some(form) = self.syntax.form(node)
                && matches!(
                    form.kind,
                    "owner" | "record" | "choice" | "module" | "function" | "unlike"
                )
            {
                let plain = |part: Node<'t>| {
                    let text = self.syntax.text(part);
                    text.split('<').next().unwrap_or(text)
                };
                names.extend(form.part("trait").map(plain));
                names.extend(form.part("name").map(plain));
            }
            above = node.parent();
        }
        if let (Some(owner), true) = (self.owner(function), names.is_empty()) {
            names.push(self.syntax.text(owner));
        }
        names
    }

    fn spelled(&self, function: Node<'t>, name: &str) -> String {
        if !self.syntax.has_modules() {
            return self.whole(function, name);
        }
        if self.is_for_unnamed(function) {
            return self.spelled_apart(function, name);
        }
        let mut words = self.around_names(function);
        words.reverse();
        words.push(name);
        words.join(".")
    }

    pub(super) fn need(&self, node: Node<'t>, part: &str) -> Outcome<Node<'t>> {
        self.syntax
            .form(node)
            .and_then(|form| form.part(part))
            .ok_or_else(|| self.unknown(node))
    }

    pub(super) fn unknown(&self, node: Node<'t>) -> Refusal {
        let text = self.syntax.text(node);
        let first = text.lines().next().unwrap_or_default();
        let short: String = first.chars().take(60).collect();
        let more = if short.len() < text.len() { "…" } else { "" };
        let why = self
            .syntax
            .reason(node)
            .map_or_else(String::new, |why| format!(": {why}"));
        refusal(
            node,
            &format!("formal cannot translate `{short}{more}`{why}"),
        )
    }

    pub(super) fn ty(&mut self, node: Node<'t>) -> Outcome<Type> {
        if let Some(ty) = self.lent_answer(node) {
            return ty;
        }
        let above = node.parent().map(|above| above.kind());
        if node.kind() == "never_type" && above == Some("function_item") {
            return Ok(Type::Never);
        }
        self.own_type(node)
            .or_else(|why| self.outside_type(self.syntax.plain(node)).ok_or(why))
            .or_else(|why| {
                let text = self.syntax.text(node).trim_start_matches('&').trim();
                self.stands_outside(text).ok_or(why)
            })
    }

    fn plain_type(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Type> {
        Ok(
            match form.setting("is").unwrap_or_else(|| self.syntax.text(node)) {
                "bool" => Type::Bool,
                "text" => Type::Text(self.units()),
                "arguments" if self.keeps_arguments(node) => Type::Text(self.units()),
                "formatter" if !self.reach.open || self.only_writes(node) => {
                    Type::Text(self.units())
                }
                "char" => Type::Char,
                "fault" => self.fault(),
                "unit" => Type::Unit,
                "unread" => Type::Opaque(UNREAD),
                "Utf8Error" => Type::Opaque("Utf8Error"),
                "FromUtf8Error" => Type::Opaque("FromUtf8Error"),
                "unwritten" => Type::Opaque(UNWRITTEN),
                "wrote" => wrote(),
                "order" => return self.order(node),
                "int" => Type::Int("int"),
                name => match width_of(name) {
                    Some(width) => Type::Int(width.name),
                    None => return self.known(node, name),
                },
            },
        )
    }

    fn own_type(&mut self, node: Node<'t>) -> Outcome<Type> {
        let node = self.syntax.plain(node);
        let own = self.syntax.text(node);
        if let Some((_, ty)) = self.generics.iter().find(|(name, _)| *name == own) {
            return Ok(ty.clone());
        }
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        let item = form.part("item");
        let first = self
            .syntax
            .text(node)
            .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
            .next()
            .unwrap_or_default();
        if own == "_" {
            return Ok(self.types.open());
        }
        let myself = self.language.setting("self").unwrap_or_default();
        if let Some(name) = own
            .strip_prefix(myself)
            .and_then(|own| own.strip_prefix("::"))
            && !myself.is_empty()
        {
            return self.linked(node, name);
        }
        if own.contains("::")
            && !matches!(form.kind, "case" | "applied")
            && !self.syntax.named("module", first).is_empty()
        {
            return Err(self.unknown(node));
        }
        let faults = ["unread", "Utf8Error", "FromUtf8Error"];
        if form.setting("is").is_some_and(|is| faults.contains(&is)) && self.is_own_name(own) {
            return self.known(node, own);
        }
        if !matches!(form.kind, "name" | "case" | "applied")
            && form.setting("is").is_none_or(|is| is != "named")
            && self.declares(first)
        {
            return Err(refusal(
                node,
                &format!("the file gives `{first}` a meaning of its own"),
            ));
        }
        Ok(match form.kind {
            "type" | "name" => return self.plain_type(node, form),
            "array_type" => {
                let item = self.ty(item.ok_or_else(|| self.unknown(node))?)?;
                let length = form.part("length").ok_or_else(|| self.unknown(node))?;
                return self.array(node, item, length);
            }
            "stands" => {
                let bound = form.part("bound").ok_or_else(|| self.unknown(node))?;
                return self.stand_in(node, self.syntax.text(bound));
            }
            "set_type" | "map_type" => return self.keyed_type(node, form),
            "applied" => return self.applied_type(node, form),
            "boxed" => return self.ty(item.ok_or_else(|| self.unknown(node))?),
            "list_type" => Type::List(Box::new(self.ty(item.ok_or_else(|| self.unknown(node))?)?)),
            "results" => {
                let mut types = Vec::new();
                for item in form.all("item") {
                    let form = self.syntax.form(item).ok_or_else(|| self.unknown(item))?;
                    let ty = self.ty(form.part("type").ok_or_else(|| self.unknown(item))?)?;
                    types.extend(form.all("name").map(|_| ty.clone()));
                }
                match types.as_slice() {
                    [only] => only.clone(),
                    _ => Type::Tuple(types),
                }
            }
            "tuple_type" => {
                let items: Vec<Node<'t>> = form.all("item").collect();
                let items: Outcome<Vec<Type>> =
                    items.into_iter().map(|item| self.ty(item)).collect();
                Type::Tuple(items?)
            }
            "case" if self.syntax.has_modules() => {
                return self.known(node, self.syntax.text(node));
            }
            "result_type" => {
                let error = form.part("error").ok_or_else(|| self.unknown(node))?;
                let good = self.ty(item.ok_or_else(|| self.unknown(node))?)?;
                Type::Result(Box::new(good), Box::new(self.ty(error)?))
            }
            "option_type" => {
                Type::Option(Box::new(self.ty(item.ok_or_else(|| self.unknown(node))?)?))
            }
            _ => return Err(self.unknown(node)),
        })
    }

    /// Whether the plain name `name` stands for a type of the code or of another library.
    fn is_own_name(&self, name: &str) -> bool {
        let whole = self.whole_path(name);
        let library = ["std::", "core::", "alloc::"];
        let kinds = ["record", "choice", "alias"];
        !name.contains("::")
            && (whole != name && !library.iter().any(|from| whole.starts_with(from))
                || kinds
                    .iter()
                    .any(|kind| !self.syntax.named(kind, name).is_empty()))
    }

    pub(super) fn line(&mut self, text: String) {
        let left = self.left_after(&text);
        self.frame.lines.push((self.frame.depth, text));
        let depth = self.frame.depth;
        let left = left.into_iter().map(|line| (depth, line));
        self.frame.lines.extend(left);
    }

    fn mark(&mut self, ty: &Type, open: char, close: char) -> String {
        self.marked.push(ty.clone());
        format!("{open}{}{close}", self.marked.len() - 1)
    }

    pub(super) fn width(&mut self, ty: &Type) -> String {
        self.mark(ty, '⟦', '⟧')
    }

    pub(super) fn lean_type(&mut self, ty: &Type) -> String {
        self.mark(ty, '⟪', '⟫')
    }

    pub(super) fn bind(&mut self, action: &str, ty: Type) -> Value {
        self.fresh += 1;
        let name = format!("v'{}", self.fresh);
        self.line(format!("let {name} ← {action}"));
        Value { text: name, ty }
    }

    pub(super) fn same(&mut self, node: Node<'t>, left: &Type, right: &Type) -> Outcome<()> {
        let mut unknown = Vec::new();
        self.types.unknowns(left, &mut unknown);
        self.types.unknowns(right, &mut unknown);
        unknown.retain(|ty| !self.types.is_number(ty));
        if self.types.unify(left, right) {
            unknown.retain(|ty| self.types.is_number(ty));
            self.numbered
                .extend(unknown.into_iter().map(|ty| (node, ty)));
            Ok(())
        } else {
            self.learns_type(node, left, right);
            Err(self.unmatched(node))
        }
    }

    pub(super) fn unmatched(&self, node: Node<'t>) -> Refusal {
        let what = format!("formal cannot match the types in `{}`", self.short(node));
        refusal(node, &what)
    }

    fn short(&self, node: Node<'t>) -> String {
        let text = self.syntax.text(node);
        text.lines()
            .next()
            .unwrap_or_default()
            .chars()
            .take(60)
            .collect()
    }

    pub(super) fn integer(&mut self, node: Node<'t>, value: &Value) -> Outcome<()> {
        let number = self.types.number();
        self.same(node, &value.ty, &number)
    }

    pub(super) fn find(&self, name: &str) -> Option<Value> {
        self.frame
            .scope
            .iter()
            .rev()
            .find(|held| held.name == name)
            .map(|held| Value {
                text: held.text.clone(),
                ty: held.ty.clone(),
            })
    }

    pub(super) fn variable(&self, node: Node<'t>, name: &str) -> Outcome<Value> {
        self.find(name).ok_or_else(|| {
            refusal(
                node,
                &format!("formal does not know what `{name}` holds here"),
            )
        })
    }

    pub(super) fn meaning(&self, node: Node<'t>, operator: &str) -> Outcome<&'static str> {
        self.language.setting(operator).ok_or_else(|| {
            refusal(
                node,
                &format!("formal does not model the operator `{operator}`"),
            )
        })
    }

    pub(super) fn overflow(&self, form: &Form<'t>) -> &'static str {
        form.setting("overflow")
            .or_else(|| self.language.setting("overflow"))
            .unwrap_or("none")
    }

    pub(super) fn fresh(&mut self) -> String {
        self.fresh += 1;
        format!("v'{}", self.fresh)
    }
}

pub(super) fn never() -> Value {
    Value {
        text: String::new(),
        ty: Type::Never,
    }
}

pub(super) fn unit() -> Value {
    Value {
        text: "()".to_string(),
        ty: Type::Unit,
    }
}

pub(super) fn refusal(node: Node<'_>, what: &str) -> Refusal {
    Refusal {
        file: None,
        line: Some(node.start_position().row + 1),
        what: what.to_string(),
    }
}

const CLASSES: [&str; 14] = [
    "Add", "Append", "Div", "Inv", "Max", "Min", "Mod", "Mul", "Neg", "One", "Pow", "Sub", "Xor",
    "Zero",
];

fn namespace(name: &str) -> String {
    let mut text = String::new();
    for word in name.split(|letter: char| !letter.is_alphanumeric() && letter != '\'') {
        let mut letters = word.chars();
        text.extend(letters.next().map(|first| first.to_ascii_uppercase()));
        text.push_str(letters.as_str());
    }
    if CLASSES.contains(&text.as_str()) {
        text.push_str("Model");
    }
    super::lean::allowed(&text)
}
