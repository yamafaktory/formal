//! The proof that a thread waits for good on a fair run.

use super::{
    super::{
        HOLDS_COMMAND,
        LeanSpec,
        induction::GROUND,
    },
    HELPER,
    SIZE,
    Served,
    Stuck,
    THREAD,
    THREADS,
    listed,
    renamed,
};

const LOOP: &str = include_str!("../../../lean/Loop.lean");

fn cases(count: usize, case: impl Fn(usize) -> String) -> String {
    let cases: Vec<String> = (0..count)
        .map(|at| format!("\n    | {at}, _ => {}", case(at)))
        .collect();
    format!(
        "{}\n    | k + {count}, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left {count} k))",
        cases.concat()
    )
}

impl LeanSpec {
    /// The file that states that `id` does not hold, because of the run in `stuck`.
    #[must_use]
    pub fn unserved(&self, id: &str, stuck: &Stuck) -> Option<String> {
        let served = self.served_of(id)?;
        let (first, rest) = stuck.around.split_first()?;
        let namespace = &self.namespace;
        let refuted = format!("{id}.formal_refuted");
        let (size, thread) = (THREADS.to_string(), stuck.thread.to_string());
        let given = |term: &str| renamed(term, &[(SIZE, &size), (THREAD, &thread)]);
        let Served { group, .. } = served;
        let defined: Vec<&str> = self
            .definitions
            .iter()
            .filter(|name| !self.properties.contains(name))
            .map(String::as_str)
            .collect();
        let defined = format!("Temporal.enabled, Temporal.taken, {}", defined.join(", "));
        let closed = format!(
            "first | (simp (decide := true) [{defined}]; done) | (simp (decide := true) [{defined}] <;> grind)"
        );
        let differ = format!(
            "intro h; first | (simp (decide := true) [{defined}] at h; done) | (simp (decide := true) [funext_iff, {defined}] at h <;> formal_points <;> grind)"
        );
        let turn = |at: u32, idle: bool| {
            if idle {
                format!("exact ⟨{at}, by decide, .inl (by {closed})⟩")
            } else {
                format!(
                    "exact ⟨{at}, by decide, .inr ⟨by {differ}, (({}) :: {})[{at}]'(by decide), by {closed}, rfl⟩⟩",
                    first,
                    listed(rest),
                )
            }
        };
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!(
            "{LOOP}
def _root_.{refuted} : Prop := ¬ _root_.{id}
open {namespace} in
theorem _root_.{refuted}.holds : _root_.{refuted} := by
  unfold _root_.{refuted}
  intro h
  refine Temporal.not_leadsTo_of_loop _ (fun ({HELPER} : Nat) => {}) (· < {size}) {} {} ({}) {}
    (fun _ h => h) rfl ?_ ?_ ?_ ?_ ?_ (h {size} {thread} (by decide))
  · first | rfl | (simp (decide := true) [{defined}]; done) | (simp (decide := true) [{defined}] <;> (repeat constructor) <;> funext j <;> grind)
  · {closed}
  · intro k hk
    {}
  · intro k hk
    match k, hk with{}
  · intro u hu
    match u, hu with{}
{HOLDS_COMMAND} \"{refuted}\"",
            given(group),
            listed(&stuck.lead),
            listed(&stuck.before),
            first,
            listed(rest),
            if stuck.before.is_empty() {
                "exact absurd hk (Nat.not_lt_zero k)".to_string()
            } else {
                let cases = cases(stuck.before.len(), |_| format!("({closed})"));
                format!("match k, hk with{cases}")
            },
            cases(stuck.around.len(), |_| format!("({closed})")),
            cases(stuck.turns.len(), |thread| {
                let (at, idle) = stuck.turns[thread];
                turn(at, idle)
            }),
        ));
        Some(format!("{}\n", lines.join("\n")))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        super::super::testing::parse,
        *,
    };

    const TICKET: &str = include_str!("../../../../../tests/fixtures/machines/Ticket.lean");

    fn stuck(before: &[&str], around: &[&str]) -> Stuck {
        let text = |actions: &[&str]| actions.iter().map(ToString::to_string).collect();
        Stuck {
            thread: 1,
            lead: text(&["Ticket.Action.take 1"]),
            before: text(before),
            around: text(around),
            turns: vec![(0, false), (0, true), (1, true)],
        }
    }

    #[test]
    fn a_refutation_names_each_place_of_the_run_and_each_thread() {
        let spec = parse(TICKET).expect("it parses");
        let id = "Ticket.non_starvation";
        let around = ["Ticket.Action.take 0", "Ticket.Action.enter 0"];
        let file = spec.unserved(id, &stuck(&[], &around)).expect("a file");
        assert!(file.contains(
            "def _root_.Ticket.non_starvation.formal_refuted : Prop := ¬ _root_.Ticket.non_starvation"
        ));
        assert!(
            file.contains(
                "[Ticket.Action.take 1] [] (Ticket.Action.take 0) [Ticket.Action.enter 0]"
            )
        );
        assert!(file.contains("(h 3 1 (by decide))"), "{file}");
        assert_eq!(file.matches(", by decide, .inr ⟨").count(), 1);
        assert_eq!(file.matches(", by decide, .inl (").count(), 2);
        assert_eq!(file.matches("\n    | 1, _ => ").count(), 2);
        assert_eq!(file.matches("\n    | 2, _ => ").count(), 1);
        let later = spec
            .unserved(id, &stuck(&["Ticket.Action.take 2"], &around))
            .expect("a file");
        assert_eq!(later.matches("\n    | 0, _ => ").count(), 3);
        assert_eq!(spec.unserved(id, &stuck(&[], &[])), None);
        assert_eq!(
            spec.unserved("Ticket.mutual_exclusion", &stuck(&[], &around)),
            None
        );
    }
}
