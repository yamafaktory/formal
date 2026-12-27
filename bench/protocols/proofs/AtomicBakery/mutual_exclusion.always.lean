import FormalGround

namespace AtomicBakery.Proof

structure Good (s : State) : Prop where
  below : ∀ i, s.pc i ≠ .p1 → i < s.n
  positive : ∀ i, s.pc i = .p4 ∨ s.pc i = .p5 ∨ s.pc i = .p6 ∨ s.pc i = .cs → 0 < s.num i
  choosing : ∀ i, s.pc i = .p2 ∨ s.pc i = .p3 ∨ s.pc i = .p4 → s.flag i = true
  unread_next : ∀ i, s.pc i = .p6 → s.unread i (s.nxt i) = true
  self : ∀ i, s.unread i i = false
  range : ∀ i j, s.unread i j = true → j < s.n
  next_reading : ∀ i, s.pc i = .p6 → s.pc (s.nxt i) = .p2 →
    s.unread (s.nxt i) i = true ∨ s.num i ≤ s.max (s.nxt i)
  next_read : ∀ i, s.pc i = .p6 → s.pc (s.nxt i) = .p3 → s.num i ≤ s.max (s.nxt i)
  asked_critical : ∀ i j, i ≠ j → j < s.n → s.pc i = .p5 ∨ s.pc i = .p6 →
    s.unread i j = false → s.pc j ≠ .cs
  asked_reading : ∀ i j, i ≠ j → j < s.n → s.pc i = .p5 ∨ s.pc i = .p6 → s.unread i j = false →
    s.pc j = .p2 → s.unread j i = true ∨ s.num i ≤ s.max j
  asked_read : ∀ i j, i ≠ j → j < s.n → s.pc i = .p5 ∨ s.pc i = .p6 → s.unread i j = false →
    s.pc j = .p3 → s.num i ≤ s.max j
  asked_before : ∀ i j, i ≠ j → j < s.n → s.pc i = .p5 ∨ s.pc i = .p6 → s.unread i j = false →
    s.pc j = .p4 ∨ s.pc j = .p5 ∨ s.pc j = .p6 → before s i j
  asked_unread : ∀ i j, i ≠ j → j < s.n → s.pc i = .p5 ∨ s.pc i = .p6 → s.unread i j = false →
    s.pc j = .p5 ∨ s.pc j = .p6 → s.unread j i = true
  entered_critical : ∀ i j, i ≠ j → j < s.n → s.pc i = .cs → s.pc j ≠ .cs
  entered_reading : ∀ i j, i ≠ j → j < s.n → s.pc i = .cs → s.pc j = .p2 →
    s.unread j i = true ∨ s.num i ≤ s.max j
  entered_read : ∀ i j, i ≠ j → j < s.n → s.pc i = .cs → s.pc j = .p3 → s.num i ≤ s.max j
  entered_before : ∀ i j, i ≠ j → j < s.n → s.pc i = .cs →
    s.pc j = .p4 ∨ s.pc j = .p5 ∨ s.pc j = .p6 → before s i j
  entered_unread : ∀ i j, i ≠ j → j < s.n → s.pc i = .cs → s.pc j = .p5 ∨ s.pc j = .p6 →
    s.unread j i = true

theorem good_init : Good init := by
  constructor <;> simp [init]

theorem good_start (s : State) (n : Nat) (h : Good s) : Good (step s (.start n)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_choose (s : State) (p : Nat) (h : Good s) : Good (step s (.choose p)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_read (s : State) (p i : Nat) (h : Good s) : Good (step s (.read p i)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_readAll (s : State) (p : Nat) (h : Good s) : Good (step s (.readAll p)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_number (s : State) (p : Nat) (h : Good s) : Good (step s (.number p)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_chosen (s : State) (p : Nat) (h : Good s) : Good (step s (.chosen p)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_pick (s : State) (p i : Nat) (h : Good s) : Good (step s (.pick p i)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_enter (s : State) (p : Nat) (h : Good s) : Good (step s (.enter p)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_compare (s : State) (p : Nat) (h : Good s) : Good (step s (.compare p)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_leave (s : State) (p : Nat) (h : Good s) : Good (step s (.leave p)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_reset (s : State) (p : Nat) (h : Good s) : Good (step s (.reset p)) := by
  simp only [step]
  split
  · cases h
    constructor <;> simp only [goto, others, before] at * <;> intros <;> formal_ground <;> grind
  · exact h

theorem good_step (s : State) (a : Action) (h : Good s) : Good (step s a) := by
  cases a with
  | start n => exact good_start s n h
  | choose p => exact good_choose s p h
  | read p i => exact good_read s p i h
  | readAll p => exact good_readAll s p h
  | number p => exact good_number s p h
  | chosen p => exact good_chosen s p h
  | pick p i => exact good_pick s p i h
  | enter p => exact good_enter s p h
  | compare p => exact good_compare s p h
  | leave p => exact good_leave s p h
  | reset p => exact good_reset s p h

theorem good_run (actions : List Action) : ∀ s, Good s → Good (actions.foldl step s) := by
  induction actions with
  | nil => exact fun _ h => h
  | cons a rest next => exact fun s h => next _ (good_step s a h)

end AtomicBakery.Proof

theorem AtomicBakery.mutual_exclusion.always.holds : AtomicBakery.mutual_exclusion.always := by
  intro actions i j ne h
  have good := Proof.good_run actions init Proof.good_init
  exact good.entered_critical i j ne (good.below j (by simp [run] at h; simp [h.2])) h.1 h.2
