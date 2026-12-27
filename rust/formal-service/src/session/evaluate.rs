//! What the spec answers on the inputs formal draws.

use std::time::Duration;

use formal_core::lean_spec::{
    Compared,
    Evaluated,
    LeanSpec,
    read_evaluation,
    read_separation,
};

use super::{
    accepted::{
        lean_answered,
        of_lean,
    },
    compare::CompareError,
    memory::{
        fresh,
        kept,
        versioned,
    },
    trace::unprinted,
};
use crate::{
    cache::ProofCache,
    checker::{
        Settled,
        Verifier,
    },
};

pub(super) const SEPARATION_TIMEOUT: Duration = Duration::from_secs(30);

pub(super) struct Fetched {
    pub(super) evaluated: Evaluated,
    pub(super) cached: bool,
}

/// The inputs of each function `spec` compares, and the spec's answer to each.
///
/// The cache answers for a spec text it has seen; Lean evaluates the rest, in
/// one run. When Lean cannot evaluate a function at the bounds of its `<name>.valid`, `spec`
/// stops drawing there, and the cache remembers that it did, for an hour when Lean ran out of time
/// or died.
///
/// # Errors
///
/// [`CompareError::Evaluation`] when Lean did not print the answers, and
/// [`CompareError::Unrun`] when formal could not run Lean.
pub(super) fn answer<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &mut LeanSpec,
) -> Result<Vec<Fetched>, CompareError> {
    let bounded = spec.bounded();
    if bounded.is_empty() {
        return answers(verifier, cache, spec, None);
    }
    let functions: Vec<&str> = spec
        .compared
        .iter()
        .map(|compared| compared.function.as_str())
        .collect();
    let key = versioned(spec, "without bounds", &spec.evaluation(&functions));
    if let Some(unbounded) = fresh::<Vec<String>>(cache, &key) {
        *spec = spec.without_bounds(&unbounded);
        return answers(verifier, cache, spec, None);
    }
    let mut by_lean = match answers(verifier, cache, spec, Some(SEPARATION_TIMEOUT)) {
        Ok(found) => return Ok(found),
        Err(error) => settles(&error),
    };
    let mut unbounded = Vec::new();
    for function in bounded {
        let alone: Vec<&Compared> = spec
            .compared
            .iter()
            .filter(|compared| compared.function == function)
            .collect();
        if let Err(error) = answers_of(verifier, spec, &alone, Some(SEPARATION_TIMEOUT)) {
            by_lean &= settles(&error);
            unbounded.push(function);
        }
    }
    let plain = spec.without_bounds(&unbounded);
    let found = answers(verifier, cache, &plain, None)?;
    kept(
        cache,
        &key,
        Settled {
            found: unbounded,
            by_lean,
        },
    );
    *spec = plain;
    Ok(found)
}

pub(super) fn settles(error: &CompareError) -> bool {
    match error {
        CompareError::Unrun(_) => false,
        CompareError::Evaluation(said) => of_lean(said),
        _ => true,
    }
}

fn answers_of<V: Verifier>(
    verifier: &V,
    spec: &LeanSpec,
    compared: &[&Compared],
    timeout: Option<Duration>,
) -> Result<Vec<Evaluated>, CompareError> {
    let functions: Vec<&str> = compared
        .iter()
        .map(|compared| compared.function.as_str())
        .collect();
    let result = verifier.verify(&spec.evaluation(&functions), timeout);
    let printed = result.printed();
    let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
    read_evaluation(compared, &printed).map_err(|unread| {
        unprinted(
            &result,
            unread,
            CompareError::Evaluation,
            CompareError::Unrun,
        )
    })
}

pub(super) fn answers<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    timeout: Option<Duration>,
) -> Result<Vec<Fetched>, CompareError> {
    let found: Vec<Option<Evaluated>> = spec
        .compared
        .iter()
        .map(|compared| {
            fresh::<Evaluated>(cache, &spec.answers_key(&compared.function)).map(|evaluated| {
                Evaluated {
                    code: compared.code.clone(),
                    ..evaluated
                }
            })
        })
        .collect();
    let missing: Vec<&Compared> = spec
        .compared
        .iter()
        .zip(&found)
        .filter(|(_, found)| found.is_none())
        .map(|(compared, _)| compared)
        .collect();
    let mut read = if missing.is_empty() {
        Vec::new()
    } else {
        answers_of(verifier, spec, &missing, timeout)?
    }
    .into_iter();
    Ok(found
        .into_iter()
        .filter_map(|found| {
            let cached = found.is_some();
            let evaluated = found.or_else(|| read.next())?;
            Some(Fetched { evaluated, cached })
        })
        .collect())
}

pub(super) fn separate<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    answered: &[Fetched],
) -> Vec<Evaluated> {
    let mutable = spec.mutable();
    let separable: Vec<&str> = answered
        .iter()
        .filter(|answered| !answered.cached)
        .map(|answered| answered.evaluated.function.as_str())
        .filter(|function| mutable.contains(function))
        .collect();
    let separation = (!separable.is_empty())
        .then(|| verifier.verify(&spec.separation(&separable), Some(SEPARATION_TIMEOUT)));
    let by_lean = separation
        .as_ref()
        .is_none_or(|result| result.success || lean_answered(result));
    let said = separation.map_or_default(|result| result.printed());
    let said: Vec<&str> = said.iter().map(String::as_str).collect();
    answered
        .iter()
        .map(|answered| {
            let mut evaluated = answered.evaluated.clone();
            if answered.cached {
                return evaluated;
            }
            if let Some(separated) = read_separation(&evaluated.function, &said) {
                for (input, answer) in separated.added {
                    evaluated.inputs.push(input);
                    evaluated.answers.push(answer);
                }
                evaluated.same = Some(separated.same);
            }
            let key = spec.answers_key(&evaluated.function);
            kept(
                cache,
                &key,
                Settled {
                    found: evaluated,
                    by_lean,
                },
            )
        })
        .collect()
}
