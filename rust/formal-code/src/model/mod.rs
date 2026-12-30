//! A Lean model of one function, from its source.

use std::{
    fmt,
    path::{
        Path,
        PathBuf,
    },
};

mod aims;
mod aliased;
mod apart;
mod asked;
mod bits;
mod blanks;
mod borrows;
mod branches;
mod build;
mod callbacks;
mod calls;
mod chosen;
mod circles;
mod closures;
mod collected;
mod drops;
mod edits;
mod erased;
mod faults;
mod files;
mod foreign;
mod functions;
mod generic;
mod given;
mod helpers;
mod hidden;
mod holes;
mod labels;
mod language;
mod late;
mod lazy;
mod lean;
mod learnt;
mod leaving;
mod lending;
mod lends;
mod lent;
mod lists;
mod locks;
mod loops;
mod loose;
mod macros;
mod makers;
mod making;
mod maps;
mod memory;
mod modules;
mod moving;
mod named;
mod names;
mod needed;
mod numbers;
mod order;
mod outside;
mod package;
mod parted;
mod passed;
mod patterns;
mod pinned;
mod placed;
mod places;
mod plainer;
mod prepared;
mod project;
mod putting;
mod quoted;
mod ranges;
mod redefined;
mod referenced;
mod rest;
mod results;
mod shadowed;
mod shapes;
mod shared;
mod shares;
mod shown;
mod sides;
mod standard;
mod statements;
mod strangers;
mod syntax;
mod tasks;
mod temporary;
mod text;
mod through;
mod together;
mod traits;
mod translate;
mod turned;
mod turns;
mod twins;
mod types;
mod unread;
mod values;
mod waiting;
mod written;

use build::{
    BUILD,
    OTHERS,
    WHOLE_BUILD,
    asked_alone,
    assumed,
    default_features,
    every_feature,
    undecided,
    with_theirs,
};
use language::{
    FILES,
    load,
};
use outside::Reach;
use prepared::Prepared;
use syntax::Syntax;
use translate::Translator;

use crate::grammar;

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

/// The features of its crate that formal reads a file with.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Features {
    /// Those that a build turns on when it names none.
    Default,
    /// All that the crate has.
    All,
    /// These, with those that they turn on, and without the default ones.
    Only(Vec<String>),
}

/// `file`, which holds `text`, then each other file of its project that it can name.
#[must_use]
pub fn project(file: &Path, text: &str) -> Vec<Part> {
    project_with(file, text, &Features::Default)
}

/// The same as [`project`], with the features that the caller chooses.
#[must_use]
pub fn project_with(file: &Path, text: &str, features: &Features) -> Vec<Part> {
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
        let parts = layout.parts(&whole, text, end, &|manifest| match features {
            Features::Default => default_features(manifest),
            Features::All => every_feature(manifest),
            Features::Only(names) => with_theirs(manifest, names.clone()),
        });
        let mut parts = parts.unwrap_or(vec![own]);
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

const ROOM: usize = 400;
const DEEPEST: usize = 4;
const CALLS: [usize; 2] = [6, 16];
const ABSENT: &str = "there is no function";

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

/// The text of a Lean spec that models the function `name` of the first of `parts`, as `version`
/// of its language reads it, or the newest one that formal knows. The function can use what the
/// other parts hold.
///
/// # Errors
///
/// A [`Refusal`] when formal cannot translate the function exactly.
pub fn model(parts: &[Part], name: &str, version: Option<&str>) -> Result<String, Refusal> {
    deep(|| Prepared::of(parts, version)?.read(name, false))
}

/// The stack that a translation gets. Code nests as deep as its author likes, and each level takes
/// a part of it.
const STACK: usize = 1 << 28;

/// What `work` gives on a thread with a stack of its own.
fn deep(work: impl FnOnce() -> Result<String, Refusal> + Send) -> Result<String, Refusal> {
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new().stack_size(STACK);
        let started = thread.spawn_scoped(scope, work);
        let started =
            started.map_err(|why| prepared::refuse(format!("formal cannot start a thread: {why}")));
        started?
            .join()
            .unwrap_or_else(|why| std::panic::resume_unwind(why))
    })
}

/// The same as [`model`], but a type or a function that no part holds becomes one that Lean knows
/// nothing about. A property of such a model holds whatever the outside code answers.
///
/// # Errors
///
/// A [`Refusal`] when formal cannot translate the rest of the function exactly.
pub fn open_model(parts: &[Part], name: &str, version: Option<&str>) -> Result<String, Refusal> {
    deep(|| {
        let mut prepared = Prepared::of(parts, version)?;
        prepared.open()?;
        prepared.read(name, true)
    })
}

/// What [`any_model`] gives, or else what [`assuming`] gives.
fn decided(parts: Vec<Part>, name: &str, version: Option<&str>) -> Result<String, Refusal> {
    let found = exact_or_open(&parts, name, version);
    match &found {
        Err(why) if undecided(&why.what).is_some() => {
            assuming(parts, name, version).unwrap_or(found)
        }
        _ => found,
    }
}

/// The model of the function `name` of `file`, which holds `text`, read with its project. When the
/// default features of its crate leave the function out, formal reads it with all of them. When
/// those leave it out too, formal reads it with only the features that a condition asks for.
///
/// # Errors
///
/// The [`Refusal`] of [`any_model`].
pub fn model_in(
    file: &Path,
    text: &str,
    name: &str,
    version: Option<&str>,
) -> Result<String, Refusal> {
    deep(|| model_here(file, text, name, version))
}

fn model_here(
    file: &Path,
    text: &str,
    name: &str,
    version: Option<&str>,
) -> Result<String, Refusal> {
    let is_rust = file.extension().is_some_and(|end| end == "rs");
    let Some(machine) = is_rust.then(|| tasks::machine(text, name)).flatten() else {
        return model_of_one(file, text, name, version);
    };
    let translate = |text: &str| Prepared::of(&project(file, text), version)?.read("turn", false);
    let why = match machine.and_then(|machine| machine.spec(name, &translate)) {
        Ok(spec) => return Ok(spec),
        Err(why) => why,
    };
    let line = why
        .line
        .map_or(String::new(), |line| format!("line {line}: "));
    let note = format!(" It is no state machine of its tasks: {line}{}.", why.what);
    let model = model_of_one(file, text, name, version)?;
    let end = model
        .find("/-- A model of ")
        .and_then(|at| Some(at + model[at..].find(" -/")?));
    Ok(end.map_or(model.clone(), |end| {
        format!("{}{note}{}", &model[..end], &model[end..])
    }))
}

fn model_of_one(
    file: &Path,
    text: &str,
    name: &str,
    version: Option<&str>,
) -> Result<String, Refusal> {
    let found = decided(project(file, text), name, version);
    let Err(why) = &found else { return found };
    let unread = format!("formal cannot translate `{name}`:");
    let is_out = |why: &Refusal| {
        let mut starts = [ABSENT, &unread, "`#![cfg("].into_iter();
        starts.any(|start| why.what.starts_with(start))
    };
    if !is_out(why) {
        return found;
    }
    let whole = decided(project_with(file, text, &Features::All), name, version);
    let whole = whole.map(|text| text.replace(BUILD, WHOLE_BUILD));
    if !whole.as_ref().is_err_and(is_out) {
        return whole;
    }
    for names in asked_alone(text).into_iter().take(DEEPEST) {
        let parts = project_with(file, text, &Features::Only(names));
        let Some(mut on) = parts[0].features.clone() else {
            break;
        };
        on.sort();
        let build = if on.is_empty() {
            "no features on Linux x86-64".to_string()
        } else {
            format!("only the features `{}` on Linux x86-64", on.join("`, `"))
        };
        let alone = decided(parts, name, version).map(|text| text.replace(BUILD, &build));
        if !alone.as_ref().is_err_and(is_out) {
            return alone;
        }
    }
    if !text.contains(&format!(
        "fn {}",
        name.rsplit(['.', ':']).next().unwrap_or(name)
    )) {
        return found;
    }
    let parts = project(file, text);
    for (target, word, conditions) in OTHERS {
        if !can_matter(&parts, word) {
            continue;
        }
        for (features, built) in [(Features::Default, BUILD), (Features::All, WHOLE_BUILD)] {
            let Some(mut on) = project_with(file, text, &features)[0].features.clone() else {
                return found;
            };
            on.extend(conditions.iter().map(|condition| assumed(condition)));
            let parts = project_with(file, text, &Features::Only(on));
            let build = built.replace("Linux x86-64", target);
            let there = decided(parts, name, version).map(|text| text.replace(BUILD, &build));
            if !there.as_ref().is_err_and(is_out) {
                return there;
            }
        }
    }
    found
}

/// Whether a condition of the first file, or one on a module that holds it, names `word`.
fn can_matter(parts: &[Part], word: &str) -> bool {
    let own = parts[0].text.contains(word);
    own || parts[0].module.iter().any(|name| {
        let declared = format!("mod {name}");
        parts.iter().any(|part| {
            part.text.match_indices(&declared).any(|(at, _)| {
                let before = &part.text[..at];
                let start = before.rfind([';', '}']).unwrap_or(0);
                before[start..].contains(word)
            })
        })
    })
}

/// The model of `name` in the build where each condition on it holds, when formal cannot decide it.
fn assuming(
    mut parts: Vec<Part>,
    name: &str,
    version: Option<&str>,
) -> Option<Result<String, Refusal>> {
    let mut held: Vec<String> = Vec::new();
    for _ in 0..DEEPEST {
        let why = match exact_or_open(&parts, name, version) {
            Ok(text) => {
                let build = format!("{BUILD}, where {} holds", held.join(" and "));
                return text
                    .contains(BUILD)
                    .then(|| Ok(text.replace(BUILD, &build)));
            }
            Err(why) => why,
        };
        let Some(condition) = undecided(&why.what) else {
            return Some(Err(why));
        };
        let words: Vec<&str> = condition.split_whitespace().collect();
        held.push(format!("cfg({})", words.join(" ")));
        for part in &mut parts {
            part.features.as_mut()?.push(assumed(condition));
        }
    }
    None
}

/// What [`model`] gives, or else what [`open_model`] gives.
///
/// # Errors
///
/// The [`Refusal`] of [`open_model`].
pub fn any_model(parts: &[Part], name: &str, version: Option<&str>) -> Result<String, Refusal> {
    deep(|| exact_or_open(parts, name, version))
}

fn exact_or_open(parts: &[Part], name: &str, version: Option<&str>) -> Result<String, Refusal> {
    within(parts, name, &|parts| from(parts, name, version))
}

/// What `work` gives on the parts that `name` needs, or on all of them when it reaches code that
/// these leave out.
fn within(
    parts: &[Part],
    name: &str,
    work: &dyn Fn(&[Part]) -> Result<String, Refusal>,
) -> Result<String, Refusal> {
    for calls in CALLS {
        let Some(needed) = needed::needed(parts, name, calls) else {
            break;
        };
        let found = work(&needed);
        let text = found
            .as_ref()
            .map_or_else(|why| &why.what, |written| written);
        if !text.contains(needed::LEFT_OUT) {
            return found;
        }
    }
    work(parts)
}

fn from(parts: &[Part], name: &str, version: Option<&str>) -> Result<String, Refusal> {
    let mut prepared = Prepared::of(parts, version)?;
    prepared.read(name, false).or_else(|why| {
        if why.what.starts_with(ABSENT) {
            return Err(why);
        }
        prepared.open()?;
        prepared.remember(version);
        prepared.read(name, true)
    })
}

/// A spec that holds the function `name` of `file` up to the statement that formal cannot
/// translate, and the rest as one unknown part. When that fails, the whole function is one unknown
/// part, for the reason `why`. It gives the types, the inputs and the code, so that a person or an agent can write the rest.
///
/// # Errors
///
/// A [`Refusal`] when formal cannot read the types of the function either.
pub fn gap_in(
    file: &Path,
    text: &str,
    name: &str,
    version: Option<&str>,
    why: &Refusal,
) -> Result<String, Refusal> {
    deep(|| gap_here(file, text, name, version, why))
}

fn gap_here(
    file: &Path,
    text: &str,
    name: &str,
    version: Option<&str>,
    why: &Refusal,
) -> Result<String, Refusal> {
    let parts = project(file, text);
    within(&parts, name, &|parts| gap_of(parts, name, version, why))
}

fn gap_of(
    parts: &[Part],
    name: &str,
    version: Option<&str>,
    why: &Refusal,
) -> Result<String, Refusal> {
    let mut prepared = Prepared::opened(parts, version)?;
    let rest = Reach {
        open: true,
        cuts: true,
        ..Reach::default()
    };
    prepared.read_with(name, rest).or_else(|_| {
        let whole = Reach {
            open: true,
            gap: Some(why.clone()),
            ..Reach::default()
        };
        prepared.read_with(name, whole)
    })
}

fn settled(
    syntax: &Syntax<'_>,
    reach: &Reach,
    conditioned: bool,
    (file, name): (&str, &str),
) -> Result<String, Refusal> {
    let mut pruned = false;
    loop {
        reach.at.set(0);
        reach.needed.borrow_mut().clear();
        reach.uncounted.borrow_mut().clear();
        let known = reach.size();
        let later = |reach: &Reach| reach.endings.borrow().len() + reach.loose.borrow().len();
        let ended = later(reach);
        let mut translator = Translator::new(syntax, reach.clone())?;
        if conditioned {
            translator.chosen.push(BUILD.to_string());
        }
        let (written, blamed) = translator.spec(file, name);
        if !reach.twins.borrow().is_empty() {
            return written;
        }
        let dropped = reach.dropped.borrow_mut().take();
        if let Some(why) = dropped {
            if reach.leaves_rest(&why) {
                continue;
            }
            return Err(why);
        }
        let Err(why) = &written else {
            if later(reach) > ended {
                continue;
            }
            if !pruned && reach.loose.borrow().len() > reach.needed.borrow().len() {
                pruned = true;
                reach.loose.replace(reach.needed.take());
                continue;
            }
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
            if undecided(&why.what).is_none() && reach.leaves_rest(why) {
                continue;
            }
            return written;
        }
    }
}
