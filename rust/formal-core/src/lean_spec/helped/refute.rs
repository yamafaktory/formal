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
    renamed,
};

const LOOP: &str = include_str!("../../../lean/Loop.lean");

fn cases(count: usize, case: impl Fn(usize) -> String) -> String {
    let cases: Vec<String> = (0..count)
        .map(|at| format!("\n    | {at}, _ => {}", case(at)))
        .collect();
    cases.concat()
}

impl LeanSpec {
    /// The file that states that `id` does not hold, because of the run in `stuck`.
    #[must_use]
    pub fn unserved(&self, id: &str, stuck: &Stuck) -> Option<String> {
        let served = self.served_of(id)?;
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
        let closed = format!("first | (simp [{defined}]; done) | (simp [{defined}] <;> grind)");
        let differ = format!(
            "intro h; first | (simp [{defined}] at h; done) | (simp [funext_iff, {defined}] at h <;> formal_points <;> grind)"
        );
        let turn = |at: u32, idle: bool| {
            if idle {
                format!("exact ⟨{at}, by decide, .inl (by {closed})⟩")
            } else {
                format!(
                    "exact ⟨{at}, by decide, .inr ⟨by {differ}, (({}) :: {})[{at}]'(by decide), by {closed}, rfl⟩⟩",
                    stuck.first, stuck.rest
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
  refine Temporal.not_leadsTo_of_loop _ (fun ({HELPER} : Nat) => {}) (· < {size}) {} ({}) {}
    (fun _ h => h) rfl ?_ ?_ ?_ ?_ (h {size} {thread} (by decide))
  · first | rfl | (simp [{defined}]; done) | (simp [{defined}] <;> (repeat constructor) <;> funext j <;> grind)
  · {closed}
  · intro k hk
    match k, hk with{}
  · intro u hu
    match u, hu with{}
{HOLDS_COMMAND} \"{refuted}\"",
            given(group),
            stuck.before,
            stuck.first,
            stuck.rest,
            cases(stuck.length, |_| format!("({closed})")),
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

    fn stuck(rest: &str, length: usize) -> Stuck {
        Stuck {
            thread: 1,
            before: "[Ticket.Action.take 1]".to_string(),
            first: "Ticket.Action.take 0".to_string(),
            rest: rest.to_string(),
            length,
            turns: vec![(0, false), (0, true), (1, true)],
        }
    }

    #[test]
    fn a_run_shows_its_loop_as_one_list() {
        assert_eq!(stuck("[]", 1).forever(), "[Ticket.Action.take 0]");
        assert_eq!(
            stuck("[Ticket.Action.enter 0]", 2).forever(),
            "[Ticket.Action.take 0, Ticket.Action.enter 0]"
        );
    }

    #[test]
    fn a_refutation_names_each_place_of_the_loop_and_each_thread() {
        let spec = parse(TICKET).expect("it parses");
        let file = spec
            .unserved(
                "Ticket.non_starvation",
                &stuck("[Ticket.Action.enter 0]", 2),
            )
            .expect("a file");
        assert!(file.contains(
            "def _root_.Ticket.non_starvation.formal_refuted : Prop := ¬ _root_.Ticket.non_starvation"
        ));
        assert!(file.contains("(h 3 1 (by decide))"), "{file}");
        assert_eq!(file.matches(", by decide, .inr ⟨").count(), 1);
        assert_eq!(file.matches(", by decide, .inl (").count(), 2);
        assert_eq!(file.matches("\n    | 1, _ => ").count(), 2);
        assert_eq!(file.matches("\n    | 2, _ => ").count(), 1);
        assert_eq!(
            spec.unserved("Ticket.mutual_exclusion", &stuck("[]", 1)),
            None
        );
    }
}
