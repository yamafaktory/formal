//! The source of a package, rewritten once and ready for each way to read it.

use std::{
    collections::HashSet,
    rc::Rc,
    sync::{
        Mutex,
        PoisonError,
    },
};

use tree_sitter::{
    Parser,
    Tree,
};

use super::{
    ABSENT,
    Part,
    Refusal,
    aliased::aliased,
    build::Build,
    edits::{
        Near,
        Rewritten,
    },
    erased::{
        conditioned,
        erased,
        usable,
    },
    language::{
        Language,
        Loaded,
    },
    load,
    macros::{
        self,
        Expander,
    },
    modelled,
    named::Named,
    outside::Reach,
    placed,
    settled,
    shadowed::apart,
    shared::{
        risky,
        trusted,
    },
    syntax::Syntax,
    twins::told_apart,
};
use crate::{
    GRAMMARS,
    grammar,
};

const ROUNDS: usize = 64;

/// `whole` with blanks in the place of each comment, so that no byte and no line moves.
fn without_comments(tree: &Tree, whole: &str) -> Option<String> {
    let mut spans = Vec::new();
    let mut waiting = vec![tree.root_node()];
    while let Some(node) = waiting.pop() {
        if matches!(node.kind(), "line_comment" | "block_comment") {
            spans.push(node.byte_range());
            continue;
        }
        let mut cursor = node.walk();
        waiting.extend(node.named_children(&mut cursor));
    }
    if spans.is_empty() {
        return None;
    }
    spans.sort_unstable_by_key(|span| span.start);
    let mut bare = String::with_capacity(whole.len());
    let mut at = 0;
    for span in spans {
        bare += &whole[at..span.start];
        let blank = whole[span.clone()].bytes().map(|byte| match byte {
            b'\n' => '\n',
            _ => ' ',
        });
        bare.extend(blank);
        at = span.end;
    }
    Some(bare + &whole[at..])
}

fn line_starts(whole: &str, rows: &[usize]) -> Vec<usize> {
    let ends = whole.match_indices('\n').map(|(at, _)| at + 1);
    let ends: Vec<usize> = std::iter::once(0).chain(ends).collect();
    rows.iter().map(|row| ends[*row]).collect()
}

fn rewritten<'b>(
    tree: &Tree,
    near: Option<&Near>,
    language: &Language,
    whole: &str,
    (known, rows, round): (&[(&str, &str)], &[usize], usize),
    build: &(dyn Fn(usize) -> Build<'b> + Sync),
) -> Option<Rewritten> {
    let own = match language.modules {
        Some(_) if round < ROUNDS => macros::macros(tree, whole),
        _ => Vec::new(),
    };
    let expander = Expander {
        macros: &own,
        library: &language.expands,
        starts: &line_starts(whole, rows),
        round,
        named: Named::of(whole),
    };
    erased((tree, near), language, whole, known, build, &expander)
}

pub(super) fn refuse(what: String) -> Refusal {
    Refusal {
        file: None,
        line: None,
        what,
    }
}

const TWINS: usize = 40;

pub(super) struct Prepared<'p> {
    parts: &'p [Part],
    loaded: &'static Loaded,
    age: usize,
    parser: Parser,
    whole: String,
    tree: Tree,
    rows: Vec<usize>,
    macros: Vec<(&'static str, &'static str)>,
    round: usize,
    conditioned: bool,
    risky: Rc<HashSet<String>>,
}

/// The last project that formal prepared for an open model. A function that formal refuses gets a
/// model with a gap instead, and then the same project comes again.
static LAST: Mutex<Option<Opened>> = Mutex::new(None);

struct Opened {
    parts: Vec<Part>,
    version: Option<String>,
    loaded: &'static Loaded,
    age: usize,
    whole: String,
    tree: Tree,
    rows: Vec<usize>,
    macros: Vec<(&'static str, &'static str)>,
    round: usize,
    conditioned: bool,
    risky: HashSet<String>,
}

impl<'p> Prepared<'p> {
    /// The same as [`Prepared::of`] and then [`Prepared::open`].
    pub(super) fn opened(parts: &'p [Part], version: Option<&str>) -> Result<Self, Refusal> {
        if let Some(prepared) = Self::remembered(parts, version) {
            return Ok(prepared);
        }
        let mut prepared = Self::of(parts, version)?;
        prepared.open()?;
        Ok(prepared)
    }

    fn remembered(parts: &'p [Part], version: Option<&str>) -> Option<Self> {
        let last = LAST.lock().unwrap_or_else(PoisonError::into_inner);
        let last = last.as_ref()?;
        if last.version.as_deref() != version || last.parts != parts {
            return None;
        }
        let mut parser = Parser::new();
        parser.set_language(&last.tree.language()).ok()?;
        Some(Self {
            parts,
            loaded: last.loaded,
            age: last.age,
            parser,
            whole: last.whole.clone(),
            tree: last.tree.clone(),
            rows: last.rows.clone(),
            macros: last.macros.clone(),
            round: last.round,
            conditioned: last.conditioned,
            risky: Rc::new(last.risky.clone()),
        })
    }

    /// Keeps the project for [`Prepared::opened`].
    pub(super) fn remember(&self, version: Option<&str>) {
        let opened = Opened {
            parts: self.parts.to_vec(),
            version: version.map(str::to_string),
            loaded: self.loaded,
            age: self.age,
            whole: self.whole.clone(),
            tree: self.tree.clone(),
            rows: self.rows.clone(),
            macros: self.macros.clone(),
            round: self.round,
            conditioned: self.conditioned,
            risky: (*self.risky).clone(),
        };
        *LAST.lock().unwrap_or_else(PoisonError::into_inner) = Some(opened);
    }

    pub(super) fn of(parts: &'p [Part], version: Option<&str>) -> Result<Self, Refusal> {
        let Some((Part { file, text, .. }, package)) = parts.split_first() else {
            return Err(refuse("formal needs a file".to_string()));
        };
        let (grammar, loaded) = grammar(file)
            .and_then(|index| Some((&GRAMMARS[index], load(index)?)))
            .ok_or_else(|| {
                refuse(format!(
                    "formal writes a model from {}, and {file} is none of them",
                    modelled().join(", ")
                ))
            })?;
        let language = &loaded.language;
        let age = match version {
            Some(version) => language.age(version).ok_or_else(|| {
                refuse(format!(
                    "formal knows {} {}, and not {version}",
                    grammar.name,
                    language.versions.join(", ")
                ))
            })?,
            None => language.versions.len() - 1,
        };
        let mut whole = text.clone();
        let mut rows = Vec::new();
        for Part { text, .. } in package {
            whole.push('\n');
            rows.push(whole.matches('\n').count());
            whole += text;
        }
        let failed = || refuse(format!("formal could not parse {file}"));
        let mut parser = Parser::new();
        let ready = parser.set_language(&(grammar.language)());
        ready.map_err(|_| failed())?;
        let mut tree = parser.parse(&whole, None).ok_or_else(failed)?;
        if language.modules.is_some()
            && let Some(bare) = without_comments(&tree, &whole)
        {
            whole = bare;
            tree = parser.parse(&whole, None).ok_or_else(failed)?;
        }
        let macros = usable(&tree, language, &whole);
        let conditioned = language.modules.is_some()
            && conditioned(tree.root_node(), &whole, &build(parts, &rows));
        let mut prepared = Self {
            parts,
            loaded,
            age,
            parser,
            whole,
            tree,
            rows,
            macros,
            round: 0,
            conditioned,
            risky: Rc::default(),
        };
        if let Some(text) = apart(&prepared.tree, &prepared.whole) {
            prepared.whole = text;
            prepared.tree = prepared.parsed(None)?;
        }
        prepared.rewrite()?;
        Ok(prepared)
    }

    fn parsed(&mut self, before: Option<&Tree>) -> Result<Tree, Refusal> {
        let failed = || refuse(format!("formal could not parse {}", self.parts[0].file));
        self.parser.parse(&self.whole, before).ok_or_else(failed)
    }

    fn rewrite(&mut self) -> Result<(), Refusal> {
        let mut near: Option<Near> = None;
        loop {
            let known = (self.macros.as_slice(), self.rows.as_slice(), self.round);
            let language = &self.loaded.language;
            let found = rewritten(
                &self.tree,
                near.as_ref(),
                language,
                &self.whole,
                known,
                &build(self.parts, &self.rows),
            );
            let Some(Rewritten {
                text,
                near: changed,
                edits,
            }) = found
            else {
                if near.take().is_none() {
                    return Ok(());
                }
                self.tree = self.parsed(None)?;
                continue;
            };
            near = Some(changed);
            self.round += 1;
            self.whole = text;
            let mut tree = self.tree.clone();
            for edit in &edits {
                tree.edit(edit);
            }
            self.tree = self.parsed(Some(&tree))?;
        }
    }

    pub(super) fn open(&mut self) -> Result<(), Refusal> {
        self.risky = Rc::new(risky(&self.tree, &self.whole));
        if let Some(text) = trusted(&self.tree, &self.whole) {
            self.whole = text;
            self.tree = self.parsed(None)?;
            self.rewrite()?;
        }
        Ok(())
    }

    pub(super) fn read(&mut self, name: &str, open: bool) -> Result<String, Refusal> {
        let reach = Reach {
            open,
            ..Reach::default()
        };
        self.read_with(name, reach)
    }

    pub(super) fn read_with(&mut self, name: &str, reach: Reach) -> Result<String, Refusal> {
        for _ in 0..TWINS {
            let (written, renamed) = self.read_once(name, reach.afresh());
            let Some(text) = renamed else {
                return written;
            };
            self.whole = text;
            self.tree = self.parsed(None)?;
        }
        self.read_once(name, reach).0
    }

    /// What formal reads, and the source where two types of one name have names of their own when it
    /// meets such types.
    fn read_once(&self, name: &str, reach: Reach) -> (Result<String, Refusal>, Option<String>) {
        if self.whole.trim().is_empty() {
            return (Err(refuse(format!("{ABSENT} `{name}`"))), None);
        }
        let language = &self.loaded.language;
        let starts = line_starts(&self.whole, &self.rows);
        let root = |part: &Part| match part.module.as_slice() {
            [] => vec!["crate".to_string()],
            held => held.to_vec(),
        };
        let modules = match language.modules {
            Some(_) => self.parts.iter().map(root).collect(),
            None => Vec::new(),
        };
        let syntax = Syntax::read(
            &self.tree,
            &self.loaded.query,
            language,
            self.age,
            &self.whole,
            starts.clone(),
            modules,
        );
        if language.modules.is_some()
            && let Some(text) = aliased(&syntax, &self.whole)
        {
            let why = "formal does not follow each alias of this code";
            return (Err(refuse(why.to_string())), Some(text));
        }
        let reach = Reach {
            open: reach.open && language.modules.is_some(),
            risky: Rc::clone(&self.risky),
            ..reach
        };
        let place = (self.parts[0].file.as_str(), name);
        let written = settled(&syntax, &reach, self.conditioned, place);
        let twins = reach.twins.borrow();
        let renamed = (!twins.is_empty()).then(|| told_apart(&syntax, &self.whole, &twins));
        let placed = |why| placed(why, &self.parts[1..], &self.macros, &self.whole, &starts);
        (written.map_err(placed), renamed.flatten())
    }
}

fn build<'b>(parts: &'b [Part], rows: &'b [usize]) -> impl Fn(usize) -> Build<'b> {
    move |row| Build {
        features: parts[rows.partition_point(|start| *start <= row)]
            .features
            .as_deref(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rewriting_adds_no_error_to_the_tree() {
        let sources = [
            "fn g<F>(k: F) where F: for<'a> Fn(&'a u8) -> u8 {}",
            "fn g(n: &u8) { S::<'_>::new(n); h::<'_>(n); }",
            "fn g() -> P { P { a: 1, #[cfg(feature = \"x\")] b: 2, } }",
            "fn g() -> P { P { a, #[cfg(feature = \"x\")] b } }",
            "fn g<T>(t: T) where T: 'static, {}",
            "fn g<T: 'static, U>(t: T) where U: Copy + 'static {}",
            "macro_rules! m { ($t:ty) => { impl A for $t {} }; (wide $t:ty) => { impl B for $t {} }; } m!(u8); m!(wide a::N);",
            "impl<'a> T for &'a mut S { fn f(self) -> Self { self } }",
            "impl P { fn f(mut self: Pin<&mut Self>) { self.as_mut().g(); self.set(P); } }",
        ];
        for source in sources {
            let part = Part {
                file: "a.rs".to_string(),
                text: source.to_string(),
                module: Vec::new(),
                features: None,
            };
            let parts = [part];
            let mut prepared = Prepared::of(&parts, None).expect("a tree");
            let clean = !prepared.tree.root_node().has_error();
            assert!(clean, "{source}\n{}", prepared.whole);
            prepared.open().expect("a tree");
            let clean = !prepared.tree.root_node().has_error();
            assert!(clean, "{source}\n{}", prepared.whole);
        }
    }
}
