//! The changed copies of a compared function, and what they say about the inputs and the properties.

use formal_core::lean_spec::{
    AID_SOURCE,
    Advice,
    Answer,
    Evaluated,
    LeanSpec,
    Mutant,
    Mutation,
    read_mutation,
    read_search,
};

use super::{
    Session,
    memory::{
        remembered,
        versioned,
    },
    search::cut_short,
};
use crate::{
    cache::ProofCache,
    checker::{
        Settled,
        Verifier,
        answered,
    },
};

const MUTANTS_SEARCHED: usize = 8;

pub(super) fn mutate<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
) -> Option<Mutation> {
    let functions = spec.mutable();
    if functions.is_empty() {
        return None;
    }
    let file = spec.mutation(&functions);
    let mutation: Mutation = remembered(cache, &versioned(spec, "mutation", &file), || {
        let result = verifier.verify(&file, None);
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let found = read_mutation(&printed);
        Settled {
            by_lean: result.success || !found.mutants.is_empty() || answered(&result),
            found,
        }
    });
    Some(mutation)
}

/// The mutants no input tells apart, one per function, and the mutants the inputs tell apart,
/// at most [`MUTANTS_SEARCHED`] of them. Without a search that answered, a mutant with the
/// function's answers on the drawn inputs is one no input tells apart.
#[must_use]
pub fn sort_mutants<'a>(
    mutation: &'a Mutation,
    evaluated: &[Evaluated],
) -> (Vec<Advice>, Vec<&'a Mutant>) {
    let mut too_few: Vec<Advice> = Vec::new();
    let mut differing: Vec<&Mutant> = Vec::new();
    for mutant in &mutation.mutants {
        let Some(evaluated) = evaluated.iter().find(|evaluated| {
            evaluated.function == mutant.function && !evaluated.inputs.is_empty()
        }) else {
            continue;
        };
        let same = evaluated
            .same
            .as_ref()
            .map_or(mutant.same, |same| same.contains(&mutant.index));
        if same {
            if too_few.iter().all(|known| known.subject != mutant.function) {
                too_few.push(Advice {
                    subject: mutant.function.clone(),
                    said: format!("inputs too few: {} gives the same answers", mutant.said),
                });
            }
        } else {
            differing.push(mutant);
        }
    }
    differing.truncate(MUTANTS_SEARCHED);
    (too_few, differing)
}

fn weak<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &LeanSpec,
    mutants: &[&Mutant],
    standing: &[&str],
) -> Vec<Advice> {
    if mutants.is_empty() || standing.is_empty() {
        return Vec::new();
    }
    let pairs: Vec<(&str, u32)> = mutants
        .iter()
        .map(|mutant| (mutant.function.as_str(), mutant.index))
        .collect();
    let aided = spec.weak_search(&pairs, standing).lean_code;
    let key = versioned(spec, "weak", &format!("{AID_SOURCE}\n{aided}"));
    let passed: Vec<String> = remembered(cache, &key, || {
        let run = |spec: &LeanSpec| {
            let search = spec.weak_search(&pairs, standing);
            let result = verifier.verify(&search.lean_code, None);
            let read = read_search(&search, &result.said());
            (search, result, read)
        };
        let aided = run(spec);
        let bare = cut_short(&aided.1, &aided.2);
        let (search, result, read) = if bare { run(&spec.bare()) } else { aided };
        let by_lean =
            !bare && (answered(&result) || read.iter().any(|answer| *answer != Answer::Silent));
        let erred: Vec<u32> = result
            .messages()
            .into_iter()
            .filter(|message| message.severity == "error")
            .filter_map(|message| message.position().0)
            .collect();
        let found = search
            .lines
            .iter()
            .zip(read)
            .filter(|((_, line), answer)| *answer == Answer::Unrefuted && !erred.contains(line))
            .map(|((id, _), _)| id.clone())
            .collect();
        Settled { found, by_lean }
    });
    standing
        .iter()
        .filter_map(|id| {
            let mutant = (0..mutants.len())
                .find(|position| passed.contains(&LeanSpec::weak_id(id, *position)))
                .map(|position| mutants[position])?;
            Some(Advice {
                subject: (*id).to_string(),
                said: format!(
                    "too weak: no counterexample when {} uses {}",
                    mutant.function, mutant.said
                ),
            })
        })
        .collect()
}

impl Session {
    /// Advise on how much the spec pins its compared functions down: the inputs that cannot
    /// tell a changed function from the spec's, the properties that still pass the search with
    /// one, and the operations Lean defines where the code may not. The advice fails nothing.
    pub(super) fn weigh<V: Verifier>(
        &mut self,
        verifier: &V,
        cache: &ProofCache,
        mutation: Option<Mutation>,
    ) {
        let (Some(spec), Some(mutation)) = (&self.lean_spec, mutation) else {
            return;
        };
        let (too_few, differing) = sort_mutants(&mutation, &self.evaluated);
        let standing: Vec<&str> = spec
            .properties
            .iter()
            .map(String::as_str)
            .filter(|id| self.refuted.iter().all(|known| known.id != *id))
            .filter(|id| !self.vacuous.iter().any(|vacuous| vacuous == id))
            .collect();
        self.too_weak = weak(verifier, cache, spec, &differing, &standing);
        self.too_few = too_few;
        self.lints = mutation.lints;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_search_that_answered_decides_which_changes_no_input_tells_apart() {
        let mutant = |index: u32, same: bool| Mutant {
            function: "R.f".to_string(),
            index,
            said: format!("change {index}"),
            same,
        };
        let mutation = Mutation {
            mutants: vec![mutant(0, true), mutant(1, false)],
            lints: Vec::new(),
        };
        let evaluated = |same: Option<Vec<u32>>, answers: &[i64]| Evaluated {
            function: "R.f".to_string(),
            code: "r.py f".to_string(),
            inputs: answers.iter().map(|_| serde_json::Value::Null).collect(),
            answers: answers.iter().map(|answer| (*answer).into()).collect(),
            same,
            left_out: 0,
            unseeded: Vec::new(),
            refused: None,
        };
        let said = |evaluated: &[Evaluated]| {
            let (too_few, differing) = sort_mutants(&mutation, evaluated);
            (
                too_few
                    .into_iter()
                    .map(|advice| advice.said)
                    .collect::<Vec<_>>(),
                differing
                    .iter()
                    .map(|mutant| mutant.index)
                    .collect::<Vec<_>>(),
            )
        };
        assert_eq!(
            said(&[evaluated(None, &[1, 2])]),
            (
                vec!["inputs too few: change 0 gives the same answers".to_string()],
                vec![1]
            )
        );
        assert_eq!(
            said(&[evaluated(Some(Vec::new()), &[1, 2, 7])]),
            (Vec::new(), vec![0, 1])
        );
        assert_eq!(
            said(&[evaluated(Some(vec![1]), &[1, 2, 7])]),
            (
                vec!["inputs too few: change 1 gives the same answers".to_string()],
                vec![0]
            )
        );
    }
}
