namespace Clh.Proof

structure Good (s : State) : Prop where
  owner : ∀ u w, s.mine u = s.mine w → u = w
  locked : ∀ u, s.locked (s.mine u) = 0 ↔ s.pc u = .idle
  free : ∀ u w, s.pc u ≠ .idle → s.pc w = .idle → s.pred u ≠ s.mine w
  tail_free : ∀ w, s.pc w = .idle → s.tail ≠ s.mine w
  entered : ∀ u, s.pc u = .critical → s.locked (s.pred u) = 0

def Queue (s : State) (place : Node → Nat) : Prop :=
  (∀ u w, s.pc u ≠ .idle → s.pc w ≠ .idle → place u = place w → u = w) ∧
  (∀ u, s.pc u ≠ .idle → (s.locked (s.pred u) = 0 ∧ ∀ w, s.pc w ≠ .idle → place u ≤ place w) ∨
    ∃ w, s.pc w ≠ .idle ∧ s.mine w = s.pred u ∧ place u = place w + 1) ∧
  ((∀ u, s.pc u = .idle) ∧ s.locked s.tail = 0 ∨
    ∃ w, s.pc w ≠ .idle ∧ s.mine w = s.tail ∧ ∀ u, s.pc u ≠ .idle → place u ≤ place w)

theorem begun_good (n : Nat) : Good (begun n) ∧ ∃ place, Queue (begun n) place :=
  ⟨by constructor <;> simp [begun], fun _ => 0, by simp [Queue, begun]⟩

theorem ask_queue (s : State) (i : Node) (place : Node → Nat) (good : Good s) (queue : Queue s place)
    (g : i < s.n ∧ s.pc i = .idle) : ∃ place, Queue (step s (.ask i)) place := by
  obtain ⟨owner, locked, free, tail_free, entered⟩ := good
  obtain ⟨one, before, last⟩ := queue
  simp only [step, if_pos g]
  rcases last with ⟨none, open_⟩ | ⟨w, hw, tail, high⟩
  · refine ⟨place, ?_, ?_, .inr ⟨i, ?_, ?_, ?_⟩⟩ <;> dsimp only <;> grind
  · have wi : w ≠ i := fun e => hw (e ▸ g.2)
    refine ⟨fun u => if u = i then place w + 1 else place u, ?_, fun u hu => ?_, .inr ⟨i, ?_, ?_, ?_⟩⟩
    · dsimp only; grind
    · dsimp only at hu ⊢
      by_cases e : u = i
      · subst e; exact .inr ⟨w, by grind, by grind, by grind⟩
      · rw [if_neg e] at hu
        rcases before u hu with ⟨a, b⟩ | ⟨v, a, b, c⟩
        · left; have := free u i hu g.2; have := b w hw; refine ⟨by grind, by grind⟩
        · exact .inr ⟨v, by grind, by grind, by grind⟩
    · dsimp only; grind
    · rfl
    · dsimp only; grind

theorem leave_queue (s : State) (i : Node) (place : Node → Nat) (good : Good s) (queue : Queue s place)
    (g : i < s.n ∧ s.pc i = .critical) : ∃ place, Queue (step s (.leave i)) place := by
  obtain ⟨owner, locked, free, tail_free, entered⟩ := good
  obtain ⟨one, before, last⟩ := queue
  simp only [step, if_pos g]
  have hi : s.pc i ≠ .idle := by rw [g.2]; decide
  have front : ∀ w, s.pc w ≠ .idle → place i ≤ place w := by
    rcases before i hi with ⟨_, b⟩ | ⟨w, a, b, _⟩
    · exact b
    · have := entered i g.2; have := locked w; grind
  refine ⟨place, ?_, fun u hu => ?_, ?_⟩
  · dsimp only; grind
  · dsimp only at hu ⊢
    have ui : u ≠ i := fun e => hu (by rw [if_pos e])
    rw [if_neg ui] at hu
    rcases before u hu with ⟨a, b⟩ | ⟨v, a, b, c⟩
    · have := one u i hu hi; have := b i hi; have := front u hu; grind
    · by_cases e : v = i
      · subst e; left
        refine ⟨by grind, fun w hw => ?_⟩
        have wi : w ≠ v := fun e => hw (by rw [if_pos e])
        rw [if_neg wi] at hw
        have := front w hw; have := one w v hw hi; grind
      · exact .inr ⟨v, by grind, by grind, c⟩
  · rcases last with ⟨none, _⟩ | ⟨w, hw, tail, high⟩
    · exact (hi (none i)).elim
    · by_cases e : w = i
      · subst e; left; dsimp only
        refine ⟨fun u => ?_, by grind⟩
        by_cases e : u = w
        · rw [if_pos e]
        · rw [if_neg e]; apply Classical.byContradiction; intro hu
          have := high u hu; have := front u hu; have := one u w hu hi; grind
      · exact .inr ⟨w, by dsimp only; grind, by dsimp only; grind, by dsimp only; grind⟩

theorem step_good (s : State) (a : Action) (h : Good s ∧ ∃ place, Queue s place) :
    Good (step s a) ∧ ∃ place, Queue (step s a) place := by
  obtain ⟨good, place, queue⟩ := h
  have same : step s a = s → Good (step s a) ∧ ∃ place, Queue (step s a) place :=
    fun e => by rw [e]; exact ⟨good, place, queue⟩
  cases a with
  | start n =>
    by_cases g : s.n = 0
    · simp only [step, if_pos g]; exact begun_good n
    · exact same (by simp only [step, if_neg g])
  | ask i =>
    by_cases g : i < s.n ∧ s.pc i = .idle
    · refine ⟨?_, ask_queue s i place good queue g⟩
      obtain ⟨owner, locked, free, tail_free, entered⟩ := good
      simp only [step, if_pos g]; constructor <;> grind
    · exact same (by simp only [step, if_neg g])
  | enter i =>
    by_cases g : i < s.n ∧ s.pc i = .waiting ∧ s.locked (s.pred i) = 0
    · obtain ⟨owner, locked, free, tail_free, entered⟩ := good
      have active : ∀ u, (if u = i then Phase.critical else s.pc u) = .idle ↔ s.pc u = .idle := by grind
      refine ⟨?_, place, ?_⟩
      · simp only [step, if_pos g]; constructor <;> grind
      · simp only [step, if_pos g, Queue, ne_eq, active] at *; exact queue
    · exact same (by simp only [step, if_neg g])
  | leave i =>
    by_cases g : i < s.n ∧ s.pc i = .critical
    · refine ⟨?_, leave_queue s i place good queue g⟩
      obtain ⟨owner, locked, free, tail_free, entered⟩ := good
      have apart : ∀ u, s.pc u ≠ .idle → u ≠ i → s.pred u ≠ s.pred i ∧ s.pred i ≠ s.tail := by
        obtain ⟨one, before, last⟩ := queue
        intro u hu ui
        have hi : s.pc i ≠ .idle := by rw [g.2]; decide
        have a := entered i g.2
        have b := before u hu; have c := before i hi; have d := one u i hu hi
        constructor
        · intro e
          rcases b with ⟨_, b⟩ | ⟨w, w1, w2, _⟩
          · have := b i hi
            rcases c with ⟨_, c⟩ | ⟨w, w1, w2, _⟩
            · have := c u hu; grind
            · have := locked w; grind
          · have := locked w; grind
        · intro e
          rcases last with ⟨none, _⟩ | ⟨w, w1, w2, _⟩
          · exact hi (none i)
          · have := locked w; grind
      have tail_apart : s.pred i ≠ s.tail := by
        obtain ⟨_, _, last⟩ := queue
        have a := entered i g.2
        rcases last with ⟨none, _⟩ | ⟨w, w1, w2, _⟩
        · have := none i; rw [g.2] at this; cases this
        · have := locked w; grind
      simp only [step, if_pos g]; constructor <;> grind
    · exact same (by simp only [step, if_neg g])

theorem good_run (actions : List Action) : ∀ s, (Good s ∧ ∃ place, Queue s place) →
    Good (actions.foldl step s) ∧ ∃ place, Queue (actions.foldl step s) place := by
  induction actions with
  | nil => exact fun _ h => h
  | cons a rest next => exact fun s h => next _ (step_good s a h)

end Clh.Proof

theorem Clh.mutual_exclusion.always.holds : Clh.mutual_exclusion.always := by
  intro actions i j hi hj
  obtain ⟨good, place, one, before, _⟩ := Proof.good_run actions init (Proof.begun_good 0)
  have front : ∀ u, (run actions).pc u = .critical →
      ∀ w, (run actions).pc w ≠ .idle → place u ≤ place w := fun u hu => by
    rcases before u (by have : (run actions).pc u = .critical := hu; simp only [run] at this; rw [this]; decide) with ⟨_, b⟩ | ⟨w, a, b, _⟩
    · exact b
    · have x := good.entered u hu; have y := good.locked w; rw [b] at y; exact (a (y.1 x)).elim
  have ai : (run actions).pc i ≠ .idle := by rw [hi]; decide
  have aj : (run actions).pc j ≠ .idle := by rw [hj]; decide
  exact one i j ai aj (Nat.le_antisymm (front i hi j aj) (front j hj i ai))
