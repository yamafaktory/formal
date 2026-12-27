//! What `formal check` prints about each trace.

use formal_core::lean_spec::TRACE_BUDGET;
use formal_service::session::{
    Partial,
    TraceCheck,
};

const CHOSEN_SHOWN: usize = 5;

fn chosen(partial: &Partial) -> String {
    let shown = partial
        .chosen
        .iter()
        .take(CHOSEN_SHOWN)
        .map(|(step, action)| format!("step {step} {action}"));
    let more = partial.chosen.len().saturating_sub(CHOSEN_SHOWN);
    shown
        .chain((more > 0).then(|| format!("and {more} more")))
        .collect::<Vec<_>>()
        .join(", ")
}

fn named(field: &str) -> &str {
    if field.is_empty() { "the state" } else { field }
}

fn left_out(partial: &Partial) -> String {
    let states = partial.steps - partial.stateless;
    let stateless = (partial.stateless > 0).then(|| {
        format!(
            "the state of {} of {} steps",
            partial.stateless, partial.steps
        )
    });
    let fields = partial
        .left_out
        .iter()
        .map(|(field, count)| format!("{} in {count} of {states} states", named(field)));
    let functions = partial
        .functions
        .iter()
        .map(|function| format!("{} at unrecorded arguments", named(function)));
    stateless
        .into_iter()
        .chain(fields)
        .chain(functions)
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn traced_lines(check: &TraceCheck) -> Vec<String> {
    let mut lines: Vec<(usize, String)> = check
        .allowed
        .iter()
        .map(|&trace| {
            let left_out = check
                .partial
                .iter()
                .find(|partial| partial.trace == trace)
                .map_or_default(|partial| {
                    [
                        ("not compared", left_out(partial)),
                        ("one explanation", chosen(partial)),
                    ]
                    .into_iter()
                    .filter(|(_, said)| !said.is_empty())
                    .map(|(kind, said)| format!("\n  {kind}: {said}"))
                    .collect::<Vec<_>>()
                    .concat()
                });
            (
                trace,
                format!("✓ trace {trace}  allowed by the spec{left_out}"),
            )
        })
        .chain(check.departed.iter().map(|departure| {
            (
                departure.trace,
                format!(
                    "✗ trace {}  departs at step {}, {}{}: spec {}, trace {}",
                    departure.trace,
                    departure.step,
                    if departure.searched {
                        "and no choice for the steps without an action fits. After "
                    } else {
                        ""
                    },
                    departure.action,
                    departure.spec,
                    departure.recorded
                ),
            )
        }))
        .collect();
    lines.extend(check.unrecorded.iter().map(|&trace| {
        (
            trace,
            format!("✗ trace {trace}  records no value of any state, so nothing was compared"),
        )
    }));
    lines.extend(check.unsettled.iter().map(|&(trace, step)| {
        (
            trace,
            format!(
                "✗ trace {trace}  not settled: the log can mean too many things. formal took \
                 {TRACE_BUDGET} steps of the spec by step {step}. Record more of the state, or \
                 more actions"
            ),
        )
    }));
    lines.sort_by_key(|(trace, _)| *trace);
    lines.into_iter().map(|(_, line)| line).collect()
}

#[cfg(test)]
mod tests {
    use formal_service::session::{
        Comparison,
        Departure,
    };
    use serde_json::json;

    use super::{
        super::{
            report::render,
            testing::session,
        },
        *,
    };

    #[test]
    fn each_trace_is_listed_in_order_with_its_departure() {
        let session = session(&[]);
        let check = TraceCheck {
            allowed: vec![0, 2],
            partial: Vec::new(),
            unrecorded: Vec::new(),
            unsettled: Vec::new(),
            departed: vec![Departure {
                trace: 1,
                step: 3,
                action: json!("inc"),
                searched: false,
                spec: json!({ "count": 4 }),
                recorded: json!({ "count": 5 }),
            }],
        };
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            Some(&check),
            &[],
            None,
        );
        assert_eq!(
            report,
            "✓ trace 0  allowed by the spec\n\
             ✗ trace 1  departs at step 3, \"inc\": spec {\"count\":4}, trace {\"count\":5}\n\
             ✓ trace 2  allowed by the spec\n\
             0 of 0 properties hold, 2 of 3 traces allowed"
        );
    }

    #[test]
    fn a_trace_names_the_actions_formal_chose_and_the_ones_it_could_not() {
        let check = TraceCheck {
            allowed: vec![0],
            partial: vec![Partial {
                steps: 7,
                chosen: (0..7).map(|step| (step, json!("inc"))).collect(),
                ..Partial::default()
            }],
            departed: vec![Departure {
                trace: 1,
                step: 1,
                action: json!("reset"),
                searched: true,
                spec: json!(0),
                recorded: json!(4),
            }],
            unrecorded: vec![2],
            unsettled: vec![(3, 11)],
        };
        assert_eq!(
            traced_lines(&check).join("\n"),
            "✓ trace 0  allowed by the spec\n  one explanation: step 0 \"inc\", step 1 \"inc\", \
             step 2 \"inc\", step 3 \"inc\", step 4 \"inc\", and 2 more\n\
             ✗ trace 1  departs at step 1, and no choice for the steps without an action fits. \
             After \"reset\": spec 0, trace 4\n\
             ✗ trace 2  records no value of any state, so nothing was compared\n\
             ✗ trace 3  not settled: the log can mean too many things. formal took 100000 steps \
             of the spec by step 11. Record more of the state, or more actions"
        );
    }
}
