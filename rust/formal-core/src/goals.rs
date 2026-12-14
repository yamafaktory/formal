//! The goals a failed proof leaves, read from Lean's `unsolved goals` error.

use std::sync::OnceLock;

use regex::Regex;

const UNSOLVED: &str = "unsolved goals\n";
const TURNSTILE: &str = "⊢ ";

/// One goal Lean could not close.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Goal {
    /// The name `case` gives the goal, when it has one.
    pub case: Option<String>,
    /// The goal as one proposition: each hypothesis bound in front of what remains to prove.
    pub proposition: String,
}

/// The goals of an `unsolved goals` error, in the order Lean printed them. Any other error
/// leaves none.
#[must_use]
pub fn unsolved(error: &str) -> Vec<Goal> {
    let Some(goals) = error.strip_prefix(UNSOLVED) else {
        return Vec::new();
    };
    goals.split("\n\n").filter_map(goal).collect()
}

fn goal(block: &str) -> Option<Goal> {
    let mut entries: Vec<String> = Vec::new();
    for line in block.split('\n') {
        match entries.last_mut() {
            Some(entry) if line.starts_with(' ') => {
                entry.push(' ');
                entry.push_str(line.trim_start());
            }
            _ => entries.push(line.to_string()),
        }
    }
    let mut entries = entries.into_iter().peekable();
    let case = entries
        .next_if(|entry| entry.starts_with("case "))
        .map(|entry| entry["case ".len()..].to_string());
    let mut proposition = String::new();
    for entry in entries {
        if let Some(target) = entry.strip_prefix(TURNSTILE) {
            proposition.push_str(target);
            return Some(Goal {
                case,
                proposition: quoted(&proposition),
            });
        }
        proposition.push_str(&binder(&entry)?);
    }
    None
}

fn binder(hypothesis: &str) -> Option<String> {
    let (names, rest) = hypothesis.split_once(" :")?;
    let names: Vec<String> = names
        .split(' ')
        .filter(|name| !name.is_empty())
        .map(str::to_string)
        .collect();
    let rest = rest.trim_start();
    if names.is_empty() || rest.is_empty() {
        return None;
    }
    let names = names.join(" ");
    Some(match rest.split_once(" := ") {
        Some((kind, value)) => format!("let {names} : {kind} := {value}; "),
        None => format!("∀ ({names} : {rest}), "),
    })
}

fn quoted(proposition: &str) -> String {
    static INACCESSIBLE: OnceLock<Regex> = OnceLock::new();
    INACCESSIBLE
        .get_or_init(|| {
            Regex::new(r"[\p{L}\p{N}_'!?₀-₉]*✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*").expect("the pattern is a literal")
        })
        .replace_all(proposition, "«$0»")
        .into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_goal_binds_its_hypotheses_and_keeps_its_case() {
        let error = "unsolved goals\ncase left\nl : List Nat\nx : Nat\nh : 0 < x\n⊢ total l ≤ total (x :: l)\n\ncase right\nl : List Nat\nx : Nat\nh : 0 < x\n⊢ l = []";
        assert_eq!(
            unsolved(error),
            [
                Goal {
                    case: Some("left".to_string()),
                    proposition:
                        "∀ (l : List Nat), ∀ (x : Nat), ∀ (h : 0 < x), total l ≤ total (x :: l)"
                            .to_string(),
                },
                Goal {
                    case: Some("right".to_string()),
                    proposition: "∀ (l : List Nat), ∀ (x : Nat), ∀ (h : 0 < x), l = []".to_string(),
                },
            ]
        );
    }

    #[test]
    fn an_inaccessible_name_is_quoted_and_names_share_their_type() {
        let error = "unsolved goals\nn✝ m : Nat\nhm : n✝ < m\n⊢ n✝ = 0";
        assert_eq!(
            unsolved(error)[0].proposition,
            "∀ («n✝» m : Nat), ∀ (hm : «n✝» < m), «n✝» = 0"
        );
    }

    #[test]
    fn a_wrapped_hypothesis_is_one_line_and_a_let_stays_a_let() {
        let error = "unsolved goals\nn : Nat\nk : Nat := n + 1\nhk :\n  k =\n    n + 1\n⊢ n = 1";
        assert_eq!(
            unsolved(error)[0].proposition,
            "∀ (n : Nat), let k : Nat := n + 1; ∀ (hk : k = n + 1), n = 1"
        );
    }

    #[test]
    fn another_error_leaves_no_goal() {
        assert_eq!(unsolved("omega could not prove the goal"), []);
    }
}
