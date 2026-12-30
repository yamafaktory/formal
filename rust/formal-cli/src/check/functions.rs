//! What `formal check` prints about each function that is compared with code.

use std::path::Path;

use formal_core::lean_spec::{
    Advice,
    LeanSpec,
    SEEDS,
};
use formal_service::session::{
    Comparison,
    Session,
};
use serde_json::Value;

use super::second::second_line;

const INLINE_INPUTS: usize = 200;

pub(super) fn compared(
    session: &Session,
    comparison: &Comparison,
    inputs: Option<&Path>,
    lines: &mut Vec<String>,
) {
    let code = session
        .lean_spec
        .as_ref()
        .map_or_default(|spec| spec.code_advice(&session.evaluated));
    let unfinished = session.lean_spec.as_ref();
    for held in unfinished.map_or_default(LeanSpec::unfinished) {
        lines.push(format!("· {}  {}", held.subject, held.said));
    }
    for function in &session.evaluated {
        let name = &function.function;
        let differed = comparison.differed.iter().find(|d| d.function == *name);
        let matched = comparison.matched.contains(name);
        let kept = comparison.kept.contains(name);
        if let Some(difference) = differed {
            lines.push(format!(
                "✗ {name}  differs from {} at {}: spec {}, code {}",
                function.code, difference.input, difference.spec, difference.code
            ));
        } else if matched {
            lines.push(format!("✓ {name}  matches {}", function.code));
        } else if kept {
            lines.push(format!(
                "✓ {name}  matches {}, as at the last match of the same spec and code",
                function.code
            ));
        } else if function.inputs.is_empty() {
            lines.push(format!(
                "✗ {name}  not compared with {}: no input is left. Add one to \
                 {name}.inputs that {name}.valid accepts, if the spec defines it",
                function.code
            ));
        } else {
            let count = function.inputs.len();
            let inline = Value::Array(function.inputs.clone()).to_string();
            let what = match inputs {
                Some(file) => format!(
                    "run {} on the {count} inputs in {}",
                    function.code,
                    file.display()
                ),
                None if inline.len() <= INLINE_INPUTS => {
                    format!("run {} on {inline}", function.code)
                }
                None => format!(
                    "{count} inputs: write them with --inputs <file>, run {} on each",
                    function.code
                ),
            };
            lines.push(format!(
                "· {name}  compare: {what}, then pass --answers <file> holding {{\"{name}\": [answers]}}"
            ));
        }
        advise(&code, name, lines);
        if function.left_out > 0 {
            lines.push(format!(
                "  formal read the first {SEEDS} of the {} numbers of {name}.valid: list in \
                 {name}.inputs any other bound that matters",
                SEEDS + function.left_out as usize
            ));
        }
        if let Some(refused) = &function.refused {
            let mut example: String = refused.example.to_string();
            if let Some((end, _)) = example.char_indices().nth(INLINE_INPUTS) {
                example.truncate(end);
                example.push('…');
            }
            lines.push(format!(
                "  {name}.valid leaves out {} of {} inputs, such as {example}: does the code refuse them?",
                refused.count, refused.drawn
            ));
        }
        if !function.unseeded.is_empty() {
            lines.push(format!(
                "  formal draws few values of {}: list in {name}.inputs the values that matter",
                function.unseeded.join(", ")
            ));
        }
        let paired = session.paired.iter().find(|(pair, _)| pair.first == *name);
        if let Some((pair, found)) = paired {
            lines.push(format!("  {}", second_line(pair, found, matched || kept)));
        }
        advise(&session.lints, name, lines);
        advise(&session.too_few, name, lines);
        if paired.is_none() && session.too_few.iter().any(|advice| advice.subject == *name) {
            lines.push(
                "  a second model, written from the code alone, can find such inputs: ask the \
                 user, then use --second"
                    .to_string(),
            );
        }
    }
}

pub(super) fn advise(advice: &[Advice], subject: &str, lines: &mut Vec<String>) {
    lines.extend(
        advice
            .iter()
            .filter(|advice| advice.subject == subject)
            .map(|advice| format!("  {}", advice.said)),
    );
}

#[cfg(test)]
mod tests {
    use formal_core::lean_spec::{
        Difference,
        Evaluated,
        Refused,
    };
    use serde_json::json;

    use super::{
        super::{
            passed,
            report::render,
            testing::{
                session,
                wrap,
            },
        },
        *,
    };

    #[test]
    fn a_function_without_answers_asks_for_them_and_fails_the_run() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(
            report.starts_with("· R.wrap  compare: run ring.py wrap on [[7,-3]], then pass --answers <file> holding {\"R.wrap\": [answers]}"),
            "{report}"
        );
        assert!(!passed(&session, &Comparison::default()));
    }

    #[test]
    fn many_inputs_are_counted_rather_than_printed() {
        let mut session = session(&[]);
        let mut many = wrap();
        many.inputs = (0..1000).map(|n| json!([n, 3])).collect();
        session.evaluated.push(many);
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(report.len() < 400, "{report}");
        assert!(report.contains("1000 inputs"), "{report}");
    }

    #[test]
    fn inputs_written_to_a_file_are_named_by_that_file() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let report = render(
            &session,
            &[],
            &Comparison::default(),
            None,
            &[],
            Some(Path::new("inputs.json")),
        );
        assert!(
            report
                .starts_with("· R.wrap  compare: run ring.py wrap on the 1 inputs in inputs.json,"),
            "{report}"
        );
    }

    #[test]
    fn a_function_with_no_input_says_so_and_does_not_pass() {
        let mut session = session(&[]);
        session.evaluated.push(Evaluated {
            inputs: Vec::new(),
            answers: Vec::new(),
            ..wrap()
        });
        let comparison = Comparison::default();
        let report = render(&session, &[], &comparison, None, &[], None);
        assert!(
            report.starts_with(
                "✗ R.wrap  not compared with ring.py wrap: no input is left. Add one to \
                 R.wrap.inputs that R.wrap.valid accepts, if the spec defines it\n0 of"
            ),
            "{report}"
        );
        assert!(!passed(&session, &comparison));
    }

    #[test]
    fn types_with_few_drawn_values_are_named_under_the_function() {
        let mut session = session(&[]);
        session.evaluated.push(Evaluated {
            unseeded: vec!["R.Vec".to_string(), "R.Held".to_string()],
            ..wrap()
        });
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(
            report.contains(
                "\n  formal draws few values of R.Vec, R.Held: list in R.wrap.inputs the \
                 values that matter\n"
            ),
            "{report}"
        );
    }

    #[test]
    fn inputs_that_valid_refuses_are_counted_under_the_function() {
        for (example, said) in [
            (json!([500, 1]), "[500,1]".to_string()),
            (json!("é".repeat(300)), format!("\"{}…", "é".repeat(199))),
        ] {
            let mut session = session(&[]);
            session.evaluated.push(Evaluated {
                refused: Some(Refused {
                    count: 38,
                    drawn: 48,
                    example,
                }),
                ..wrap()
            });
            let report = render(&session, &[], &Comparison::default(), None, &[], None);
            assert!(
                report.contains(&format!(
                    "\n  R.wrap.valid leaves out 38 of 48 inputs, such as {said}: does the code refuse them?\n"
                )),
                "{report}"
            );
        }
    }

    #[test]
    fn numbers_of_valid_that_seed_no_input_are_counted_under_the_function() {
        let mut session = session(&[]);
        session.evaluated.push(Evaluated {
            left_out: 2,
            ..wrap()
        });
        let report = render(&session, &[], &Comparison::default(), None, &[], None);
        assert!(
            report.contains(
                "\n  formal read the first 16 of the 18 numbers of R.wrap.valid: list in \
                 R.wrap.inputs any other bound that matters\n"
            ),
            "{report}"
        );
    }

    #[test]
    fn a_difference_names_the_input_and_both_answers() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let comparison = Comparison {
            uncompared: Vec::new(),
            kept: Vec::new(),
            matched: Vec::new(),
            differed: vec![Difference {
                function: "R.wrap".to_string(),
                input: json!([7, -3]),
                spec: json!(1),
                code: json!(-2),
            }],
        };
        let report = render(&session, &[], &comparison, None, &[], None);
        assert!(
            report.starts_with("✗ R.wrap  differs from ring.py wrap at [7,-3]: spec 1, code -2"),
            "{report}"
        );
        assert!(!passed(&session, &comparison));
    }

    #[test]
    fn a_matching_function_passes() {
        let mut session = session(&[]);
        session.evaluated.push(wrap());
        let comparison = Comparison {
            uncompared: Vec::new(),
            kept: Vec::new(),
            matched: vec!["R.wrap".to_string()],
            differed: Vec::new(),
        };
        assert_eq!(
            render(&session, &[], &comparison, None, &[], None),
            "✓ R.wrap  matches ring.py wrap\n0 of 0 properties hold, 1 of 1 functions match the code"
        );
        assert!(passed(&session, &comparison));
    }

    #[test]
    fn a_match_kept_from_before_counts_and_says_so() {
        let mut session = session(&[]);
        session.evaluated = vec![wrap()];
        let comparison = Comparison {
            uncompared: Vec::new(),
            kept: vec!["R.wrap".to_string()],
            ..Comparison::default()
        };
        assert_eq!(
            render(&session, &[], &comparison, None, &[], None),
            "✓ R.wrap  matches ring.py wrap, as at the last match of the same spec and code\n0 of 0 properties hold, 1 of 1 functions match the code"
        );
        assert!(passed(&session, &comparison));
    }
}
