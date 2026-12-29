//! The source of a package, rewritten once and ready for each way to read it.

use tree_sitter::{
    Parser,
    Tree,
};

use super::{
    Part,
    Refusal,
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
    outside::Reach,
    placed,
    settled,
    shared::trusted,
    syntax::Syntax,
};
use crate::{
    GRAMMARS,
    grammar,
};

const ROUNDS: usize = 64;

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
    build: &dyn Fn(usize) -> Build<'b>,
) -> Option<Rewritten> {
    let own = match language.modules {
        Some(_) if round < ROUNDS => macros::macros(tree, whole),
        _ => Vec::new(),
    };
    let expander = Expander {
        macros: &own,
        starts: &line_starts(whole, rows),
        round,
    };
    erased((tree, near), language, whole, known, build, &expander)
}

fn refuse(what: String) -> Refusal {
    Refusal {
        file: None,
        line: None,
        what,
    }
}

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
}

impl<'p> Prepared<'p> {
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
        let tree = parser.parse(&whole, None).ok_or_else(failed)?;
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
        };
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
        if let Some(text) = trusted(&self.tree, &self.whole) {
            self.whole = text;
            self.tree = self.parsed(None)?;
            self.rewrite()?;
        }
        Ok(())
    }

    pub(super) fn read(&self, name: &str, open: bool) -> Result<String, Refusal> {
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
        let reach = Reach {
            open: open && language.modules.is_some(),
            ..Reach::default()
        };
        let place = (self.parts[0].file.as_str(), name);
        let written = settled(&syntax, &reach, self.conditioned, place);
        written.map_err(|why| placed(why, &self.parts[1..], &self.macros, &self.whole, &starts))
    }
}

fn build<'b>(parts: &'b [Part], rows: &'b [usize]) -> impl Fn(usize) -> Build<'b> {
    move |row| Build {
        features: parts[rows.partition_point(|start| *start <= row)]
            .features
            .as_deref(),
    }
}
