//! A Lean model of one function, from its source.

use std::{
    fmt,
    path::{
        Path,
        PathBuf,
    },
};

use tree_sitter::Parser;

mod bits;
mod faults;
mod functions;
mod helpers;
mod language;
mod lean;
mod lists;
mod names;
mod package;
mod patterns;
mod shapes;
mod statements;
mod syntax;
mod text;
mod translate;
mod types;
mod values;

use language::{
    FILES,
    load,
};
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

/// The language that formal writes a model of `file` from.
#[must_use]
pub fn language_of(file: &str) -> Option<&'static str> {
    let index = grammar(file)?;
    load(index).map(|_| GRAMMARS[index].name)
}

/// Whether `other` belongs to the package of `file`, so that a function of `file` can name what
/// `other` holds. Each comes with its text.
#[must_use]
pub fn together(file: &str, text: &str, other: &str, other_text: &str) -> bool {
    let index = grammar(file);
    let Some(loaded) = index.filter(|_| index == grammar(other)).and_then(load) else {
        return false;
    };
    let own = loaded.language.package(file, text);
    file != other && own.is_some() && own == loaded.language.package(other, other_text)
}

/// The text of a Lean spec that models the function `name` of `source`, the text of `file`, as
/// `version` of its language reads it, or the newest one that formal knows. `package` holds the
/// other files of its package, each with its text.
///
/// # Errors
///
/// A [`Refusal`] when formal cannot translate the function exactly.
pub fn model(
    file: &str,
    source: &str,
    package: &[(String, String)],
    name: &str,
    version: Option<&str>,
) -> Result<String, Refusal> {
    let refuse = |what: String| Refusal {
        file: None,
        line: None,
        what,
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
    let mut whole = source.to_string();
    let mut starts = Vec::new();
    for (_, text) in package {
        whole.push('\n');
        starts.push(whole.len());
        whole += text;
    }
    let mut parser = Parser::new();
    let tree = parser
        .set_language(&(grammar.language)())
        .ok()
        .and_then(|()| parser.parse(&whole, None))
        .ok_or_else(|| refuse(format!("formal could not parse {file}")))?;
    let syntax = Syntax::read(&tree, &loaded.query, language, age, &whole, starts.clone());
    let written = Translator::new(&syntax).and_then(|translator| translator.spec(file, name));
    written.map_err(|refusal| {
        let lines = |end: usize| whole[..end].matches('\n').count();
        let line = refusal.line.unwrap_or_default();
        let part = starts.partition_point(|start| lines(*start) < line);
        match part.checked_sub(1) {
            Some(at) => Refusal {
                file: Some(package[at].0.clone()),
                line: Some(line - lines(starts[at])),
                ..refusal
            },
            None => refusal,
        }
    })
}
