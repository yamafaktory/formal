//! A Lean model of one function, from its source.

use std::{
    fmt,
    sync::OnceLock,
};

use tree_sitter::{
    Parser,
    Query,
};

mod lean;
mod syntax;
mod translate;
mod types;

use syntax::Syntax;
use translate::Translator;

use crate::{
    GRAMMARS,
    bare,
    grammar,
};

const QUERIES: [(&str, &str); 3] = [
    ("go", include_str!("../../queries/model/go.scm")),
    ("python", include_str!("../../queries/model/python.scm")),
    ("rust", include_str!("../../queries/model/rust.scm")),
];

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
    QUERIES.iter().map(|(name, _)| *name).collect()
}

/// The text of a Lean spec that models the function `name` of `source`, the text of `file`.
///
/// # Errors
///
/// A [`Refusal`] when formal cannot translate the function exactly.
pub fn model(file: &str, source: &str, name: &str) -> Result<String, Refusal> {
    let refuse = |what: String| Refusal { line: None, what };
    let index = grammar(file)
        .filter(|index| position(*index).is_some())
        .ok_or_else(|| {
            refuse(format!(
                "formal writes a model from {}, and {file} is none of them",
                modelled().join(", ")
            ))
        })?;
    let mut parser = Parser::new();
    let tree = parser
        .set_language(&(GRAMMARS[index].language)())
        .ok()
        .and_then(|()| parser.parse(source, None))
        .ok_or_else(|| refuse(format!("formal could not parse {file}")))?;
    let syntax = Syntax::read(&tree, query(index), source);
    Translator::new(&syntax)?.spec(file, bare(name))
}

fn position(index: usize) -> Option<usize> {
    QUERIES
        .iter()
        .position(|(name, _)| *name == GRAMMARS[index].name)
}

fn query(index: usize) -> &'static Query {
    static COMPILED: [OnceLock<Query>; QUERIES.len()] = [const { OnceLock::new() }; QUERIES.len()];
    let at = position(index).expect("the caller checked that the language has a query");
    COMPILED[at].get_or_init(|| {
        Query::new(&(GRAMMARS[index].language)(), QUERIES[at].1)
            .unwrap_or_else(|error| panic!("queries/model/{}.scm: {error}", QUERIES[at].0))
    })
}
