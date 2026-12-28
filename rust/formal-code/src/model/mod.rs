//! A Lean model of one function, from its source.

use std::{
    fmt,
    path::{
        Path,
        PathBuf,
    },
};

use tree_sitter::{
    Parser,
    Tree,
};

mod bits;
mod blanks;
mod build;
mod circles;
mod closures;
mod collected;
mod erased;
mod faults;
mod functions;
mod generic;
mod helpers;
mod holes;
mod labels;
mod language;
mod late;
mod lazy;
mod lean;
mod lent;
mod lists;
mod loops;
mod macros;
mod makers;
mod maps;
mod memory;
mod modules;
mod names;
mod order;
mod outside;
mod package;
mod passed;
mod patterns;
mod project;
mod ranges;
mod results;
mod shapes;
mod shared;
mod shown;
mod sides;
mod statements;
mod syntax;
mod text;
mod through;
mod traits;
mod translate;
mod turned;
mod types;
mod values;
mod waiting;
mod written;

use build::{
    BUILD,
    Build,
};
use erased::{
    conditioned,
    erased,
    usable,
};
use language::{
    FILES,
    Language,
    load,
};
use macros::Expander;
use outside::Reach;
use shared::trusted;
use syntax::Syntax;
use translate::Translator;

use crate::{
    GRAMMARS,
    grammar,
};

/// Why formal wrote no model of a function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Refusal {
    /// The other file of the package that holds the line, when the asked file does not.
    pub file: Option<String>,
    /// The line of the code, from 1, when one line is the reason.
    pub line: Option<usize>,
    /// What formal cannot translate there.
    pub what: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(file) = &self.file {
            write!(f, "{file}: ")?;
        }
        match self.line {
            Some(line) => write!(f, "line {line}: {}", self.what),
            None => f.write_str(&self.what),
        }
    }
}

/// The languages formal can write a model from.
#[must_use]
pub fn modelled() -> Vec<&'static str> {
    FILES.iter().map(|files| files.name).collect()
}

/// The version of its language that the project of `file` declares, and the file that says so.
/// `read` gives the text of a file, or nothing when there is none.
#[must_use]
pub fn declared(file: &Path, read: impl Fn(&Path) -> Option<String>) -> Option<(PathBuf, String)> {
    load(grammar(file.to_str()?)?)?
        .language
        .declared(file, read)
}

/// One file that a model can read, with the module it holds in a language that has modules.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Part {
    /// The path of the file, as a refusal names it.
    pub file: String,
    /// What the file holds.
    pub text: String,
    /// The path of its module, from the name of its crate.
    pub module: Vec<String>,
    /// The features that the default build of its crate turns on, when formal knows them.
    pub features: Option<Vec<String>>,
}

/// `file`, which holds `text`, then each other file of its project that it can name.
#[must_use]
pub fn project(file: &Path, text: &str) -> Vec<Part> {
    let shown = file.display().to_string();
    let own = Part {
        file: shown.clone(),
        text: text.to_string(),
        module: Vec::new(),
        features: None,
    };
    let (Some(loaded), Ok(whole)) = (grammar(&shown).and_then(load), file.canonicalize()) else {
        return vec![own];
    };
    let end = file
        .extension()
        .and_then(|end| end.to_str())
        .unwrap_or_default();
    if let Some(layout) = &loaded.language.modules {
        let mut parts = layout.parts(&whole, text, end).unwrap_or(vec![own]);
        parts[0].file = shown;
        return parts;
    }
    let others = project::neighbours(&loaded.language, &whole, text).into_iter();
    let others = others.map(|(file, text)| Part {
        file,
        text,
        module: Vec::new(),
        features: None,
    });
    std::iter::once(own).chain(others).collect()
}

const ROUNDS: usize = 64;
const ROOM: usize = 400;

fn placed(
    mut refusal: Refusal,
    package: &[Part],
    macros: &[(&str, &str)],
    whole: &str,
    starts: &[usize],
) -> Refusal {
    for (name, call) in macros.iter().filter(|(_, call)| *call != "match") {
        refusal.what = refusal
            .what
            .replace(&format!("{call}("), &format!("{name}("));
    }
    let lines = |end: usize| whole[..end].matches('\n').count();
    let line = refusal.line.unwrap_or_default();
    let part = starts.partition_point(|start| lines(*start) < line);
    match part.checked_sub(1) {
        Some(at) => Refusal {
            file: Some(package[at].file.clone()),
            line: Some(line - lines(starts[at])),
            ..refusal
        },
        None => refusal,
    }
}

fn line_starts(whole: &str, rows: &[usize]) -> Vec<usize> {
    let ends = whole.match_indices('\n').map(|(at, _)| at + 1);
    let ends: Vec<usize> = std::iter::once(0).chain(ends).collect();
    rows.iter().map(|row| ends[*row]).collect()
}

fn rewritten<'b>(
    tree: &Tree,
    language: &Language,
    whole: &str,
    (known, rows, round): (&[(&str, &str)], &[usize], usize),
    build: &dyn Fn(usize) -> Build<'b>,
) -> Option<String> {
    let own = match language.modules {
        Some(_) if round < ROUNDS => macros::macros(tree, whole),
        _ => Vec::new(),
    };
    let expander = Expander {
        macros: &own,
        starts: &line_starts(whole, rows),
        round,
    };
    erased(tree, language, whole, known, build, &expander)
}

/// The text of a Lean spec that models the function `name` of the first of `parts`, as `version`
/// of its language reads it, or the newest one that formal knows. The function can use what the
/// other parts hold.
///
/// # Errors
///
/// A [`Refusal`] when formal cannot translate the function exactly.
pub fn model(parts: &[Part], name: &str, version: Option<&str>) -> Result<String, Refusal> {
    modelled_as(parts, name, version, false)
}

/// The same as [`model`], but a type or a function that no part holds becomes one that Lean knows
/// nothing about. A property of such a model holds whatever the outside code answers.
///
/// # Errors
///
/// A [`Refusal`] when formal cannot translate the rest of the function exactly.
pub fn open_model(parts: &[Part], name: &str, version: Option<&str>) -> Result<String, Refusal> {
    modelled_as(parts, name, version, true)
}

fn modelled_as(
    parts: &[Part],
    name: &str,
    version: Option<&str>,
    open: bool,
) -> Result<String, Refusal> {
    let refuse = |what: String| Refusal {
        file: None,
        line: None,
        what,
    };
    let Some((
        Part {
            file, text: source, ..
        },
        package,
    )) = parts.split_first()
    else {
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
    let mut whole = source.clone();
    let mut starts = Vec::new();
    for Part { text, .. } in package {
        whole.push('\n');
        starts.push(whole.len());
        whole += text;
    }
    let mut parser = Parser::new();
    let failed = || refuse(format!("formal could not parse {file}"));
    let ready = parser.set_language(&(grammar.language)());
    ready.map_err(|_| failed())?;
    let mut tree = parser.parse(&whole, None).ok_or_else(failed)?;
    let rows: Vec<usize> = starts
        .iter()
        .map(|start| whole[..*start].matches('\n').count())
        .collect();
    let macros = usable(&tree, language, &whole);
    let build = |row: usize| Build {
        features: parts[rows.partition_point(|start| *start <= row)]
            .features
            .as_deref(),
    };
    let conditioned = language.modules.is_some() && conditioned(tree.root_node(), &whole, &build);
    if open && let Some(text) = trusted(&tree, &whole) {
        whole = text;
        tree = parser.parse(&whole, None).ok_or_else(failed)?;
    }
    let mut round = 0;
    while let Some(text) = rewritten(&tree, language, &whole, (&macros, &rows, round), &build) {
        round += 1;
        whole = text;
        tree = parser.parse(&whole, None).ok_or_else(failed)?;
    }
    if !macros.is_empty() || language.modules.is_some() {
        starts = line_starts(&whole, &rows);
    }
    let modules = match loaded.language.modules {
        Some(_) => {
            let root = |part: &Part| match part.module.as_slice() {
                [] => vec!["crate".to_string()],
                held => held.to_vec(),
            };
            parts.iter().map(root).collect()
        }
        None => Vec::new(),
    };
    let syntax = Syntax::read(
        &tree,
        &loaded.query,
        language,
        age,
        &whole,
        starts.clone(),
        modules,
    );
    let reach = Reach {
        open: open && language.modules.is_some(),
        ..Reach::default()
    };
    let written = settled(&syntax, &reach, conditioned, (file, name));
    written.map_err(|refusal| placed(refusal, package, &macros, &whole, &starts))
}

fn settled(
    syntax: &Syntax<'_>,
    reach: &Reach,
    conditioned: bool,
    (file, name): (&str, &str),
) -> Result<String, Refusal> {
    loop {
        let known = reach.size();
        let mut translator = Translator::new(syntax, reach.clone())?;
        if conditioned {
            translator.chosen.push(BUILD.to_string());
        }
        let (written, blamed) = translator.spec(file, name);
        let Err(why) = &written else {
            return written;
        };
        if let Some((node, held)) = blamed
            && reach.open
            && reach.size() == known
            && held == *why
        {
            reach.blanks.borrow_mut().insert(node, held);
        }
        if reach.size() == known || known > ROOM {
            return written;
        }
    }
}
