//! A Lean model of one function, from its source.

use std::fmt;

use tree_sitter::Parser;

mod language;
mod lean;
mod syntax;
mod translate;
mod types;

use language::{
    FILES,
    load,
};
use syntax::Syntax;
use translate::Translator;

use crate::{
    GRAMMARS,
    bare,
    grammar,
};

/// Why formal wrote no model of a function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Refusal {
    /// The line of the code, from 1, when one line is the reason.
    pub line: Option<usize>,
    /// What formal cannot translate there.
    pub what: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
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

/// The text of a Lean spec that models the function `name` of `source`, the text of `file`, as
/// `version` of its language reads it, or the newest one that formal knows.
///
/// # Errors
///
/// A [`Refusal`] when formal cannot translate the function exactly.
pub fn model(
    file: &str,
    source: &str,
    name: &str,
    version: Option<&str>,
) -> Result<String, Refusal> {
    let refuse = |what: String| Refusal { line: None, what };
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
    let mut parser = Parser::new();
    let tree = parser
        .set_language(&(grammar.language)())
        .ok()
        .and_then(|()| parser.parse(source, None))
        .ok_or_else(|| refuse(format!("formal could not parse {file}")))?;
    let syntax = Syntax::read(&tree, &loaded.query, language, age, source);
    Translator::new(&syntax)?.spec(file, bare(name))
}
