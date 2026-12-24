//! A second model of the same code: how formal loads it, proves it equal, and prints that.

use std::path::Path;

use formal_core::lean_spec::{
    LeanSpec,
    Pair,
    Second,
};
use formal_server::AppState;
use formal_service::{
    checker::Checker,
    session::{
        SecondModel,
        Sessions,
    },
};

use crate::approve;

pub(super) fn second_of(spec: &LeanSpec, second: Option<&Path>) -> Result<Option<Second>, String> {
    second
        .map(|second| {
            spec.second(&approve::load(second)?)
                .map_err(|e| e.to_string())
        })
        .transpose()
}

pub(super) fn equal(state: &AppState, second: &Second) -> Result<Vec<String>, String> {
    let joint = Sessions::default()
        .open_spec(&state.runner, &state.cache, second.spec.clone())
        .map_err(|e| format!("the two models do not compose: {e}"))?;
    let mut joint = joint
        .lock()
        .map_err(|_| "the session lock is poisoned".to_string())?;
    let open: Vec<String> = joint
        .work_ids()
        .into_iter()
        .filter(|id| joint.refuted.iter().all(|refuted| refuted.id != *id))
        .map(String::from)
        .collect();
    joint.prove(
        &Checker::new(&state.runner, state.table),
        &state.cache,
        &open,
    );
    Ok(joint.cached_ids().into_iter().map(String::from).collect())
}

pub(super) fn second_line(pair: &Pair, found: &SecondModel, matched: bool) -> String {
    let second = &pair.second;
    let apart = match found {
        SecondModel::Proved => {
            return format!("{second} answers the same on every input: Lean proves it");
        }
        SecondModel::Unanswered => {
            return format!("the search for an input where {second} answers apart gave no answer");
        }
        SecondModel::Searched(apart) => apart,
    };
    let Some((input, first, other)) = apart.apart.first() else {
        return format!(
            "{second} answers the same on {} inputs, and Lean does not prove it on all",
            apart.tried
        );
    };
    let count = apart.apart.len();
    let decided = if matched {
        format!("the code answers {first} too, so {second} is wrong there")
    } else {
        "the code's answer says which one is wrong".to_string()
    };
    format!(
        "{second} answers {other} at {input}, where this spec answers {first} ({count} of {} \
         inputs answer apart): {decided}",
        apart.tried
    )
}

#[cfg(test)]
mod tests {
    use formal_core::lean_spec::Apart;
    use serde_json::json;

    use super::*;

    #[test]
    fn a_second_model_says_whether_lean_proves_it_equal_or_where_it_answers_apart() {
        let pair = Pair {
            first: "Small.small".to_string(),
            second: "Other.small".to_string(),
            id: "FormalSecond.small".to_string(),
        };
        let searched = |apart| SecondModel::Searched(Apart { apart, tried: 1029 });
        let at_60 = (json!(60), json!(false), json!(true));
        let lines = [
            second_line(&pair, &SecondModel::Proved, true),
            second_line(&pair, &searched(Vec::new()), true),
            second_line(&pair, &SecondModel::Unanswered, true),
            second_line(&pair, &searched(vec![at_60.clone()]), true),
            second_line(&pair, &searched(vec![at_60.clone(), at_60]), false),
        ];
        assert_eq!(
            lines,
            [
                "Other.small answers the same on every input: Lean proves it",
                "Other.small answers the same on 1029 inputs, and Lean does not prove it on all",
                "the search for an input where Other.small answers apart gave no answer",
                "Other.small answers true at 60, where this spec answers false (1 of 1029 inputs \
                 answer apart): the code answers false too, so Other.small is wrong there",
                "Other.small answers true at 60, where this spec answers false (2 of 1029 inputs \
                 answer apart): the code's answer says which one is wrong",
            ]
        );
    }
}
