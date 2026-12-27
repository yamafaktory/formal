//! The search for a counterexample to each property.

use std::{
    sync::atomic::{
        AtomicUsize,
        Ordering,
    },
    time::{
        Duration,
        Instant,
    },
};

use formal_core::{
    lean_spec::{
        Answer,
        LeanSpec,
        Refutation,
        Search,
        read_search,
    },
    proof_cache::sha256_hex,
};
use formal_lean::{
    audit::UNAUDITED,
    lanes::in_parallel,
    run::TIMED_OUT,
    verifier::LeanResult,
};

use super::memory::{
    fresh,
    kept,
};
use crate::{
    cache::ProofCache,
    checker::{
        Settled,
        Verifier,
    },
};

/// What the search found over the properties of a spec.
#[derive(Debug, Default)]
pub struct Found {
    /// The properties it found a counterexample to.
    pub refuted: Vec<Refutation>,
    /// The properties where a hypothesis failed on each input it drew.
    pub vacuous: Vec<String>,
    /// The properties it did not answer.
    pub unsearched: Vec<Unsearched>,
}

/// A property that the search for a counterexample did not answer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Unsearched {
    /// The property, as `<namespace>.<name>`.
    pub id: String,
    /// Why Lean gave no answer.
    pub why: NoAnswer,
}

impl std::fmt::Display for Unsearched {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "not searched for a counterexample: Lean {}", self.why)
    }
}

/// Why a Lean run gave no answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NoAnswer {
    /// It ran out of its time.
    Time,
    /// Lean stopped on this error.
    Error(String),
    /// Lean printed no answer.
    Silent,
}

impl NoAnswer {
    pub(super) fn of(result: &LeanResult) -> Self {
        let named = |data: &str| result.errors.iter().any(|error| error.data == data);
        if named(TIMED_OUT) {
            return Self::Time;
        }
        if named(UNAUDITED) {
            return Self::Silent;
        }
        result
            .errors
            .iter()
            .map(|error| sentence(&error.data))
            .find(|said| !said.is_empty())
            .map_or(Self::Silent, Self::Error)
    }
}

/// The first line of a Lean message and the lines Lean indents under it, as one line.
fn sentence(message: &str) -> String {
    let mut lines = message.lines();
    let first = lines.next().unwrap_or_default();
    std::iter::once(first)
        .chain(lines.take_while(|line| line.starts_with(char::is_whitespace)))
        .flat_map(str::split_whitespace)
        .collect::<Vec<_>>()
        .join(" ")
}

impl std::fmt::Display for NoAnswer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Time => write!(f, "ran out of time"),
            Self::Error(error) => write!(f, "stopped on an error: {error}"),
            Self::Silent => write!(f, "printed no answer"),
        }
    }
}

/// The properties of `spec` that have a counterexample, and those where a hypothesis failed on
/// each input the search drew, from the cache or from Lean.
///
/// The search only advises: a property it cannot test, or a Lean that never
/// ran, refutes nothing. Only a search Lean answered is cached. A run that ended at the time limit
/// is not tried again for an hour under the same limit.
pub fn search<V: Verifier>(verifier: &V, cache: &ProofCache, spec: &LeanSpec) -> Found {
    let keys: Vec<String> = spec
        .properties
        .iter()
        .map(|id| spec.search_key(id))
        .collect();
    let found = searched(verifier, cache, spec, &keys, |spec, missing| {
        let ids: Vec<&str> = missing
            .iter()
            .map(|&at| spec.properties[at].as_str())
            .collect();
        spec.search(&ids)
    });
    let mut answer = Found::default();
    for (id, found) in spec.properties.iter().zip(found) {
        let why = match found {
            Ok(Answer::Refuted(refutation)) => {
                answer.refuted.push(refutation);
                continue;
            }
            Ok(Answer::Vacuous) => {
                answer.vacuous.push(id.clone());
                continue;
            }
            Ok(Answer::Unrefuted) => continue,
            Ok(Answer::Untested { said }) => NoAnswer::Error(sentence(&said)),
            Ok(Answer::Silent) => NoAnswer::Silent,
            Err(lost) => lost,
        };
        answer.unsearched.push(Unsearched {
            id: id.clone(),
            why,
        });
    }
    answer
}

/// A search alone in its file gets at least this part of the time of one check, because Lean needs
/// some of it to start.
const SHORTEST_SHARE: u32 = 6;

/// Whether Lean ran out of time or died before the end of the file.
fn unfinished(result: &LeanResult) -> bool {
    NoAnswer::of(result) == NoAnswer::Time
        || result.errors.iter().any(|error| error.data == UNAUDITED)
}

pub(super) fn cut_short(result: &LeanResult, answers: &[Answer]) -> bool {
    unfinished(result) || answers.iter().all(|answer| *answer == Answer::Silent)
}

/// The answer of each search under `keys`, from the cache or from one Lean run of the file
/// `search` builds for those the cache misses, or why it has none. Only an answer Lean gave is
/// cached.
///
/// When Lean does not reach the end of that file, each search runs again in a file of its own.
/// Those runs share the time of one check, so that a slow one leaves time for the rest.
pub(super) fn searched<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    keys: &[String],
    search: impl Fn(&LeanSpec, &[usize]) -> Search + Sync,
) -> Vec<Result<Answer, NoAnswer>> {
    let late = sha256_hex(&format!(
        "lean-spec-search-late:{}:{}",
        verifier.limit().as_secs(),
        keys.join(",")
    ));
    let mut found: Vec<Result<Answer, NoAnswer>> = keys
        .iter()
        .map(|key| cache.load(key).ok_or(NoAnswer::Silent))
        .collect();
    let open = |found: &[Result<Answer, NoAnswer>]| -> Vec<usize> {
        (0..keys.len()).filter(|&at| found[at].is_err()).collect()
    };
    let missing = open(&found);
    if missing.is_empty() {
        return found;
    }
    if let Some(timed_out) = fresh::<Vec<usize>>(cache, &late) {
        for at in missing {
            if timed_out.contains(&at) {
                found[at] = Err(NoAnswer::Time);
            }
        }
        return found;
    }
    let run = |spec: &LeanSpec, asked: &[usize], limit: Option<Duration>| {
        let search = search(spec, asked);
        let result = verifier.verify(&search.lean_code, limit);
        let answers = read_search(&search, &result.said());
        (result, answers)
    };
    let keep = |found: &mut Vec<Result<Answer, NoAnswer>>, asked: &[usize], answers: &[Answer]| {
        for (&at, answer) in asked.iter().zip(answers) {
            if found[at].is_err() && *answer != Answer::Silent {
                cache.save(&keys[at], answer);
                found[at] = Ok(answer.clone());
            }
        }
    };
    let (result, answers) = run(spec, &missing, None);
    for &at in &missing {
        found[at] = Err(NoAnswer::of(&result));
    }
    keep(&mut found, &missing, &answers);
    if !cut_short(&result, &answers) {
        return found;
    }
    let left = open(&found);
    let mut again = vec![None];
    if unfinished(&result) && left.len() > 1 {
        again.extend(left.iter().copied().map(Some));
    }
    let lanes = verifier.lanes().max(1);
    let waiting = AtomicUsize::new(again.len() - 1);
    let started = Instant::now();
    let read = in_parallel(&again, lanes + 1, |alone| {
        let Some(at) = *alone else {
            let mut answers = run(&spec.bare(), &left, None).1;
            for answer in &mut answers {
                if matches!(answer, Answer::Untested { .. }) {
                    *answer = Answer::Silent;
                }
            }
            return (None, answers);
        };
        let turns = waiting.fetch_sub(1, Ordering::Relaxed).div_ceil(lanes);
        let time = verifier.limit().saturating_sub(started.elapsed());
        if time.is_zero() {
            return (Some(NoAnswer::Time), Vec::new());
        }
        let share = time / u32::try_from(turns).unwrap_or(u32::MAX);
        let least = verifier.limit() / SHORTEST_SHARE;
        let (result, answers) = run(spec, &[at], Some(share.max(least).min(time)));
        (Some(NoAnswer::of(&result)), answers)
    });
    for (alone, (lost, answers)) in again.iter().zip(read).rev() {
        if let (Some(at), Some(lost)) = (*alone, lost) {
            found[at] = Err(lost);
            keep(&mut found, &[at], &answers);
        } else {
            keep(&mut found, &left, &answers);
        }
    }
    let open = open(&found);
    if unfinished(&result) && !open.is_empty() {
        let entry = Settled {
            found: open
                .into_iter()
                .filter(|&at| found[at] == Err(NoAnswer::Time))
                .collect::<Vec<usize>>(),
            by_lean: false,
        };
        kept(cache, &late, entry);
    }
    found
}
