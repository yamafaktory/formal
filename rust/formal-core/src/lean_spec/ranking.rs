//! The proofs that list each state of a machine.

use super::{
    LeanSpec,
    induction::{
        InductiveProof,
        part,
    },
    liveness::assumption_terms,
    machine::{
        Machine,
        Predicate,
    },
};
use crate::lean_text::names_code;

const RANKED_ROWS: &str = r#"instance (priority := high) {n : Nat} {β : Type} [Repr β] : Repr (Fin n → β) :=
  ⟨fun f _ => f!"(Temporal.row {repr ((List.finRange n).map f)} rfl)"⟩"#;

const TABLE: &str = include_str!("../../lean/Table.lean");

const RANKED: &str = include_str!("../../lean/Ranked.lean");

const CLOSED: &str = include_str!("../../lean/Closed.lean");

const DECIDED_ROWS: &str = "instance {n : Nat} {β : Type} [DecidableEq β] : DecidableEq (Fin n → β) := Temporal.decideRows";

const RANK_MARK: &str = "formal-ranked";

/// The most states a ranked proof covers. The kernel checks each state against each action.
pub const RANKED_STATES: u32 = 10_000;

/// The states a walk reached, in its order. For a liveness property, each entry holds the state,
/// its ranks with the place of the condition that helps in each, its own index, and the index of
/// the state each action leads to. For invariants, it holds the state and those last indices.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Ranking {
    /// One Lean term per state: `(<state>, [(<rank>, <condition>)], <index>, [<index>])`, or
    /// `(<state>, [<index>])`.
    pub entries: Vec<String>,
    /// Each invariant that fails in a reached state, with the actions that lead there.
    pub broken: Vec<(String, String)>,
}

impl Ranking {
    /// How many pairs of a state and an action the kernel checks.
    #[must_use]
    pub fn pairs(&self) -> u32 {
        let actions = self
            .entries
            .first()
            .and_then(|entry| entry.rsplit_once('['))
            .map_or(1, |(_, moves)| moves.matches(',').count() + 1);
        u32::try_from(self.entries.len() * actions).unwrap_or(u32::MAX)
    }
}

/// What a file that lists the states of a machine printed under `id`.
#[must_use]
pub fn read_ranking(id: &str, printed: &[&str]) -> Option<Ranking> {
    let ranked = format!("{RANK_MARK} {id} ranked\u{1f}");
    let broken = format!("{RANK_MARK} {id} broken\u{1f}");
    let parts = |line: &str| {
        line.trim_end()
            .split('\u{1f}')
            .map(str::to_string)
            .collect()
    };
    let lines = || printed.iter().flat_map(|text| text.lines());
    let ranking = Ranking {
        entries: lines()
            .find_map(|line| line.strip_prefix(&ranked))
            .map_or_default(parts),
        broken: lines()
            .filter_map(|line| line.strip_prefix(&broken)?.trim_end().split_once('\u{1f}'))
            .map(|(name, trace)| (name.to_string(), trace.to_string()))
            .collect(),
    };
    (!ranking.entries.is_empty() || !ranking.broken.is_empty()).then_some(ranking)
}

fn braun(entries: &[String], at: &[usize]) -> String {
    let Some((first, rest)) = at.split_first() else {
        return ".leaf".to_string();
    };
    let odd: Vec<usize> = rest.iter().step_by(2).copied().collect();
    let even: Vec<usize> = rest.iter().skip(1).step_by(2).copied().collect();
    format!(
        "(.node {} {} {})",
        braun(entries, &odd),
        entries[*first],
        braun(entries, &even)
    )
}

impl LeanSpec {
    /// Equality of the machine's types that the kernel can compute. The one Lean derives for a
    /// structure rewrites along the equality of each field, and the kernel stops there when the
    /// field is a function. So a structure compares its fields instead, when Lean can compare each
    /// one on its own.
    fn kernel_equality(&self, machine: &Machine) -> Vec<String> {
        let mut lines = vec![DECIDED_ROWS.to_string()];
        lines.extend(self.listed_values());
        lines.extend(self.deriving(Some(machine), &["DecidableEq"], ""));
        lines.extend(machine.structures.iter().map(|declared| {
            let path = format!("{}.{declared}", self.namespace);
            format!(
                "instance : DecidableEq {path} := by\n  \
                 first\n  \
                 | exact fun a b => match a, b with\n    \
                 | .mk .., .mk .. => @decidable_of_iff _ _ (Iff.of_eq ({path}.mk.injEq ..)).symm inferInstance\n  \
                 | exact inferInstance"
            )
        }));
        lines
    }

    /// The file that walks the machine of the liveness property `id` and prints the ranks of
    /// its states, when the walk reaches each state within [`RANKED_STATES`].
    #[must_use]
    pub fn ranking(&self, id: &str) -> Option<String> {
        let (_, actions) = self.explored()?;
        let liveness = self.liveness_of(id)?;
        let namespace = &self.namespace;
        let (mut lines, _) = self.exploration_parts(&[], "", false, Some(RANKED_ROWS));
        let mut decision = |predicate: &Predicate| {
            let (instance, decided) = self.decided(predicate);
            lines.extend(instance);
            decided
        };
        let start = liveness.start.as_ref().map_or_else(
            || "none".to_string(),
            |start| format!("(some {})", decision(start)),
        );
        let goal = decision(&liveness.goal);
        let needs: Vec<String> = liveness
            .needs
            .iter()
            .map(|need| need.term(&mut decision))
            .collect();
        lines.push(format!(
            "namespace {namespace}\n#eval IO.println (FormalRank.report \"{RANK_MARK}\" \"{id}\" \
             (FormalLasso.build [{namespace}.init] {namespace}.step {} {} {RANKED_STATES}) [{}] {start} {goal})\nend {namespace}",
            actions.complete(),
            RANKED_STATES,
            needs.join(", "),
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// A file that lists every state the machine reaches, and where each action leads from it.
    /// It lists none when the walk stops past [`RANKED_STATES`] states. It also names each of
    /// `invariants` that fails in a state it reached.
    #[must_use]
    pub fn closing(&self, invariants: &[&str]) -> Option<String> {
        let (_, actions) = self.explored()?;
        let namespace = &self.namespace;
        let (mut lines, _) = self.exploration_parts(&[], "", false, Some(RANKED_ROWS));
        let mut broken = Vec::new();
        for name in invariants {
            let (instance, holds) = self.decision(name);
            lines.push(instance);
            broken.push(format!(
                "if let some i := g.states.findIdx? (fun s => !{holds} s) then\n    \
                 IO.println s!\"{RANK_MARK} {namespace} broken\\x1f{name}\\x1f{{(repr (FormalLasso.back (g.parent.map some) i).2).pretty 1000000000}}\"\n  "
            ));
        }
        lines.push(format!(
            "namespace {namespace}\n#eval\n  \
             let g := FormalLasso.build [{namespace}.init] {namespace}.step {} {} {RANKED_STATES}\n  \
             let rows := g.states.toList.zipIdx.map fun (s, i) =>\n    \
             s!\"({{(repr s).pretty 1000000000}}, {{g.edges[i]!.toList.map (·.2)}})\"\n  \
             do\n  {}IO.println (if g.complete then \"{RANK_MARK} {namespace} ranked\\x1f\" ++ \"\\x1f\".intercalate rows\n    \
             else \"{RANK_MARK} {namespace} unranked\")\nend {namespace}",
            actions.complete(),
            RANKED_STATES,
            broken.concat(),
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// The proof that each of `invariants` holds in every state of `reached`, which no action leaves.
    #[must_use]
    pub fn closed_proof(&self, invariants: &[&str], reached: &Ranking) -> Option<InductiveProof> {
        let (machine, actions) = self.explored()?;
        let holds = self.conjunction(invariants, "s");
        let table = self.table(
            "formal_closed",
            &format!("{} × List Nat", machine.state),
            reached,
        )?;
        let namespace = &self.namespace;
        let mut lines = vec![format!("{TABLE}\n{}", CLOSED.trim_end())];
        lines.extend(self.bounds());
        lines.extend(self.kernel_equality(machine));
        lines.extend(invariants.iter().map(|name| self.decidable(name)));
        lines.push(format!(
            "namespace {namespace}\n{table}\n\
             theorem formal_closed.formal_checked : Temporal.closed init step (fun s => {holds})\n    \
             {} formal_closed.formal_table = true := by\n  \
             decide +kernel\n\
             theorem formal_closed (actions : List _) : (fun s => {holds}) (actions.foldl step init) :=\n  \
             Temporal.always_of_closed formal_closed.formal_complete formal_closed.formal_checked actions\n\
             end {namespace}",
            actions.list(),
        ));
        lines.extend(invariants.iter().enumerate().map(|(at, name)| {
            let id = self.always(name);
            format!(
                "theorem _root_.{id}.holds : _root_.{id} := fun actions =>\n  \
                 (_root_.{namespace}.formal_closed actions){}",
                part(at, invariants.len()),
            )
        }));
        Some(InductiveProof {
            lean_code: format!("{}\n", lines.join("\n")),
            starts: Vec::new(),
            results: 0,
        })
    }

    /// The table of `listed`, whose entries have type `entry`, and the proof that the actions of the
    /// machine are complete. No entry may name code that Lean runs.
    fn table(&self, name: &str, entry: &str, listed: &Ranking) -> Option<String> {
        let (_, actions) = self.explored()?;
        if listed.entries.is_empty() || listed.entries.iter().any(|entry| names_code(entry)) {
            return None;
        }
        let entries: Vec<String> = listed
            .entries
            .iter()
            .map(|entry| format!("\n{entry}"))
            .collect();
        let order: Vec<usize> = (0..entries.len()).collect();
        Some(format!(
            "theorem {name}.formal_complete : ∀ b, b ∈ {} := {}\n\
             set_option maxRecDepth 100000 in\n\
             set_option maxHeartbeats 0 in\n\
             noncomputable def {name}.formal_table : Temporal.Table ({entry}) :=\n  {}\n\
             set_option maxHeartbeats 0 in",
            actions.list(),
            actions.proof(),
            braun(&entries, &order),
        ))
    }

    /// A proof of the liveness property `id` from the ranks of its states: each step keeps the
    /// rank, lowers it or reaches the goal, and the condition that helps the state does not let a
    /// run keep it.
    #[must_use]
    pub fn ranked_proof(&self, id: &str, ranking: &Ranking) -> Option<String> {
        let (machine, actions) = self.explored()?;
        let liveness = self.liveness_of(id)?;
        let namespace = &self.namespace;
        let name = &liveness.name;
        let list = actions.list();
        let state = &machine.state;
        let table = self.table(name, &format!("Temporal.Ranked ({state})"), ranking)?;
        let prop = |predicate: &Predicate| predicate.meant(namespace);
        let start = liveness
            .start
            .as_ref()
            .map_or_else(|| format!("(fun s => s = {namespace}.init)"), prop);
        let goal = prop(&liveness.goal);
        let mut lines = vec![format!("{TABLE}\n{}", RANKED.trim_end())];
        lines.extend(self.kernel_equality(machine));
        lines.extend(
            liveness
                .start
                .iter()
                .chain([&liveness.goal])
                .filter_map(|predicate| self.decided(predicate).0),
        );
        let needs: Vec<String> = liveness
            .needs
            .iter()
            .map(|need| {
                need.term(&mut |predicate| {
                    let (instance, decided) = self.decided(predicate);
                    lines.extend(instance);
                    decided
                })
            })
            .collect();
        let needs = needs.join(", ");
        let (each, whole) = assumption_terms(&liveness.needs);
        let eventually = if liveness.start.is_none() {
            format!("Temporal.eventually_of_leadsTo (p := {start}) rfl\n    ")
        } else {
            String::new()
        };
        lines.push(format!("namespace {namespace}"));
        if let Some(bounds) = self.bounds() {
            lines.insert(1, bounds);
            lines.extend(
                liveness.start.iter().chain([&liveness.goal]).filter_map(
                    |predicate| match predicate {
                        Predicate::Term(term) => Some(format!(
                            "instance : DecidablePred ({term} : {state} → Prop) := inferInstance"
                        )),
                        Predicate::Named(_) => None,
                    },
                ),
            );
        }
        lines.push(format!(
            "{table}\n\
             theorem {name}.formal_checked : Temporal.checked init step {start}\n    \
             {goal} [{needs}] {list} {name}.formal_table = true := by\n  \
             decide +kernel\n\
             theorem _root_.{id}.holds : _root_.{id} := by\n  \
             unfold _root_.{id}\n  \
             exact {eventually}(Temporal.leadsTo_of_checked [{needs}]\n    \
             (fun _ h => {each})\n    \
             ((Temporal.needs_possible init step [{needs}] {list} (by decide +kernel)).imp fun _ h => {whole})\n    \
             {list} {id}.formal_complete {id}.formal_table {id}.formal_checked)\n\
             end {namespace}"
        ));
        Some(format!("{}\n", lines.join("\n")))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::{
            machine::plain_structure_pattern,
            testing::{
                LIVE,
                parse,
            },
        },
        *,
    };

    #[test]
    fn the_ranks_are_read_one_entry_for_each_state() {
        let printed = [
            "noise",
            "formal-ranked Live.a_fair_reset_empties_it ranked\u{1f}(a, [(1, 0)], 0, [0, 1])\u{1f}(b, [], 1, [1, 1])",
        ];
        assert_eq!(
            read_ranking("Live.a_fair_reset_empties_it", &printed),
            Some(Ranking {
                broken: Vec::new(),
                entries: vec![
                    "(a, [(1, 0)], 0, [0, 1])".to_string(),
                    "(b, [], 1, [1, 1])".to_string()
                ],
            })
        );
        assert_eq!(read_ranking("Live.two_comes", &printed), None);
        assert_eq!(
            read_ranking("Live.two_comes", &["formal-ranked Live.two_comes unranked"]),
            None
        );
    }

    #[test]
    fn the_kernel_compares_a_structure_through_its_fields() {
        let equality = |source: &str| {
            let spec = parse(source).expect("it parses");
            spec.kernel_equality(spec.machine.as_ref().expect("a machine"))
        };
        let lines = equality(LIVE);
        assert_eq!(lines[0], DECIDED_ROWS);
        assert!(
            lines
                .iter()
                .any(|line| line.contains("Live.State.mk.injEq"))
        );
        assert!(lines.contains(&"deriving instance DecidableEq for Live.Action".to_string()));
        assert!(lines.contains(&"deriving instance DecidableEq for Live.State".to_string()));
    }

    #[test]
    fn only_a_structure_without_a_parameter_or_a_type_compares_through_its_fields() {
        let found = |code: &str| -> Vec<String> {
            plain_structure_pattern()
                .captures_iter(code)
                .map(|found| found[1].to_string())
                .collect()
        };
        assert_eq!(
            found(
                "structure Base where\n  a : Nat\nstructure State extends Base where\n  b : Nat\n\
                 structure Pair (α : Type) where\n  c : α\nstructure Box {α : Type} where\n  d : Nat\n\
                 structure Good (s : State) : Prop where\n  e : s.a = 0\ninductive Kind where\n  | one\n"
            ),
            ["Base", "State"]
        );
    }

    #[test]
    fn a_ranking_counts_each_state_once_for_each_action() {
        let ranking = Ranking {
            broken: Vec::new(),
            entries: vec![
                "({ xs := [1, 2] }, [(1, 0)], 0, [0, 1, 1])".to_string(),
                "({ xs := [] }, [], 1, [0, 0, 0])".to_string(),
            ],
        };
        assert_eq!(ranking.pairs(), 6);
    }

    #[test]
    fn the_table_puts_entry_i_where_temporal_table_get_looks_for_it() {
        let entries: Vec<String> = (0..6).map(|at| at.to_string()).collect();
        let order: Vec<usize> = (0..6).collect();
        assert_eq!(
            braun(&entries, &order),
            "(.node (.node (.node .leaf 3 .leaf) 1 (.node .leaf 5 .leaf)) 0 (.node (.node .leaf 4 .leaf) 2 .leaf))"
        );
    }

    #[test]
    fn an_invariant_is_proved_from_the_states_its_machine_reaches() {
        let spec = parse(include_str!(
            "../../../../tests/fixtures/machines/Peterson.lean"
        ))
        .expect("it parses");
        let file = spec.closing(&["mutual_exclusion"]).expect("a file");
        assert!(file.contains("if g.complete then"), "{file}");
        let entry = |state: &str| Ranking {
            entries: vec![format!("({state}, [0, 0])")],
            broken: Vec::new(),
        };
        let proof = spec
            .closed_proof(&["mutual_exclusion"], &entry("Peterson.init"))
            .expect("a proof");
        assert!(
            proof.lean_code.contains(
                "theorem _root_.Peterson.mutual_exclusion.always.holds : \
                 _root_.Peterson.mutual_exclusion.always := fun actions =>\n  \
                 (_root_.Peterson.formal_closed actions)\n"
            ),
            "{}",
            proof.lean_code
        );
        assert_eq!(
            spec.closed_proof(&["mutual_exclusion"], &entry("IO.println 1")),
            None
        );
        assert_eq!([part(0, 1), part(0, 3), part(2, 3)], ["", ".1", ".2.2"]);
    }

    #[test]
    fn a_ranked_proof_needs_entries_that_name_no_code() {
        let spec = parse(LIVE).expect("it parses");
        let ranking = Ranking {
            broken: Vec::new(),
            entries: vec!["({ count := 0 }, [], 0, [1, 0])".to_string()],
        };
        let proof = spec
            .ranked_proof("Live.a_fair_reset_empties_it", &ranking)
            .expect("a proof");
        assert!(
            proof.contains(
                "Temporal.leadsTo_of_checked \
                 [.again (fun formal_a => decide (formal_a = Action.reset))]"
            ),
            "{proof}"
        );
        let eventually = spec
            .ranked_proof("Live.two_comes", &ranking)
            .expect("a proof");
        assert!(
            eventually.contains("Temporal.eventually_of_leadsTo"),
            "{eventually}"
        );
        let code = Ranking {
            broken: Vec::new(),
            entries: vec!["(IO.println 1, [], 0, [0])".to_string()],
        };
        assert_eq!(spec.ranked_proof("Live.two_comes", &code), None);
    }
}
