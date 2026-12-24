namespace FormalBounds

class Low {α : Type} [LE α] (p : α → Prop) (low : outParam α) : Prop where
  le : ∀ i, p i → low ≤ i

class High {α : Type} [LT α] (p : α → Prop) (high : outParam α) : Prop where
  lt : ∀ i, p i → i < high

class Below {α : Type} [LE α] (p : α → Prop) (low : outParam α) : Prop where
  holds : ∀ i, ¬ low ≤ i → p i

class Above {α : Type} [LT α] (p : α → Prop) (high : outParam α) : Prop where
  holds : ∀ i, ¬ i < high → p i

scoped instance {a : Int} : Low (fun i => a ≤ i) a := ⟨fun _ h => h⟩
scoped instance {a : Int} : Low (fun i => a < i) (a + 1) := ⟨fun _ h => h⟩
scoped instance {a : Int} : Low (fun i => i ≥ a) a := ⟨fun _ h => h⟩
scoped instance {a : Int} : Low (fun i => i > a) (a + 1) := ⟨fun _ h => h⟩

scoped instance {b : Int} : High (fun i => i < b) b := ⟨fun _ h => h⟩
scoped instance {b : Int} : High (fun i => i ≤ b) (b + 1) := ⟨fun _ h => Int.lt_add_one_of_le h⟩
scoped instance {b : Int} : High (fun i => b > i) b := ⟨fun _ h => h⟩
scoped instance {b : Int} : High (fun i => b ≥ i) (b + 1) := ⟨fun _ h => Int.lt_add_one_of_le h⟩

scoped instance {a : Nat} : Low (fun i => a ≤ i) a := ⟨fun _ h => h⟩
scoped instance {a : Nat} : Low (fun i => a < i) (a + 1) := ⟨fun _ h => h⟩
scoped instance {a : Nat} : Low (fun i => i ≥ a) a := ⟨fun _ h => h⟩
scoped instance {a : Nat} : Low (fun i => i > a) (a + 1) := ⟨fun _ h => h⟩

scoped instance {b : Nat} : High (fun i => i < b) b := ⟨fun _ h => h⟩
scoped instance {b : Nat} : High (fun i => i ≤ b) (b + 1) := ⟨fun _ h => Nat.lt_succ_of_le h⟩
scoped instance {b : Nat} : High (fun i => b > i) b := ⟨fun _ h => h⟩
scoped instance {b : Nat} : High (fun i => b ≥ i) (b + 1) := ⟨fun _ h => Nat.lt_succ_of_le h⟩

section
variable {α : Type} {p q : α → Prop} {a : α} {n : String}

scoped instance [LE α] [Low q a] : Low (fun i => p i ∧ q i) a := ⟨fun i h => Low.le i h.2⟩
scoped instance [LE α] [Low p a] : Low (fun i => p i ∧ q i) a := ⟨fun i h => Low.le i h.1⟩
scoped instance [LT α] [High q a] : High (fun i => p i ∧ q i) a := ⟨fun i h => High.lt i h.2⟩
scoped instance [LT α] [High p a] : High (fun i => p i ∧ q i) a := ⟨fun i h => High.lt i h.1⟩

scoped instance [LE α] [Below q a] : Below (fun i => p i → q i) a :=
  ⟨fun i h _ => Below.holds i h⟩
scoped instance [LE α] [Low p a] : Below (fun i => p i → q i) a :=
  ⟨fun i h holds => absurd (Low.le i holds) h⟩
scoped instance [LT α] [Above q a] : Above (fun i => p i → q i) a :=
  ⟨fun i h _ => Above.holds i h⟩
scoped instance [LT α] [High p a] : Above (fun i => p i → q i) a :=
  ⟨fun i h holds => absurd (High.lt i holds) h⟩
end

theorem between_iff {p : Int → Prop} {a b : Int} [Low p a] [High p b] :
    (∃ k, k < (b - a).toNat ∧ p (a + k)) ↔ ∃ i, p i := by
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨_, h⟩
  · rintro ⟨i, h⟩
    have low := Low.le i h
    have high := High.lt i h
    refine ⟨(i - a).toNat, by omega, ?_⟩
    rwa [Int.toNat_of_nonneg (by omega), show a + (i - a) = i by omega]

theorem throughout_iff {p : Int → Prop} {a b : Int} [Below p a] [Above p b] :
    (∀ k, k < (b - a).toNat → p (a + k)) ↔ ∀ i, p i := by
  constructor
  · intro h i
    by_cases low : a ≤ i
    · by_cases high : i < b
      · have := h (i - a).toNat (by omega)
        rwa [Int.toNat_of_nonneg (by omega), show a + (i - a) = i by omega] at this
      · exact Above.holds i high
    · exact Below.holds i low
  · exact fun h _ _ => h _

theorem under_iff {p : Nat → Prop} {b : Nat} [High p b] : (∃ i, i < b ∧ p i) ↔ ∃ i, p i :=
  ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, High.lt i h, h⟩⟩

theorem up_to_iff {p : Nat → Prop} {b : Nat} [Above p b] : (∀ i, i < b → p i) ↔ ∀ i, p i :=
  ⟨fun h i => if low : i < b then h i low else Above.holds i low, fun h i _ => h i⟩

theorem from_iff {p : Nat → Prop} {a b : Nat} [Low p a] [High p b] :
    (∃ k, k < b - a ∧ p (a + k)) ↔ ∃ i, p i := by
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨_, h⟩
  · rintro ⟨i, h⟩
    have low := Low.le i h
    have high := High.lt i h
    refine ⟨i - a, by omega, ?_⟩
    rwa [show a + (i - a) = i by omega]

theorem all_from_iff {p : Nat → Prop} {a b : Nat} [Below p a] [Above p b] :
    (∀ k, k < b - a → p (a + k)) ↔ ∀ i, p i := by
  constructor
  · intro h i
    by_cases low : a ≤ i
    · by_cases high : i < b
      · have := h (i - a) (by omega)
        rwa [show a + (i - a) = i by omega] at this
      · exact Above.holds i high
    · exact Below.holds i low
  · exact fun h _ _ => h _

scoped instance (priority := low) {p : Int → Prop} {a b : Int} [Low p a] [High p b]
    [DecidablePred p] : Decidable (∃ i, p i) := decidable_of_iff _ between_iff

scoped instance (priority := low) {p : Int → Prop} {a b : Int} [Below p a] [Above p b]
    [DecidablePred p] : Decidable (∀ i, p i) := decidable_of_iff _ throughout_iff

scoped instance (priority := low) {p : Nat → Prop} {a b : Nat} [Low p a] [High p b]
    [DecidablePred p] : Decidable (∃ i, p i) := decidable_of_iff _ from_iff

scoped instance (priority := low) {p : Nat → Prop} {a b : Nat} [Below p a] [Above p b]
    [DecidablePred p] : Decidable (∀ i, p i) := decidable_of_iff _ all_from_iff

scoped instance (priority := low - 1) {p : Nat → Prop} {b : Nat} [High p b] [DecidablePred p] :
    Decidable (∃ i, p i) := decidable_of_iff _ under_iff

scoped instance (priority := low - 1) {p : Nat → Prop} {b : Nat} [Above p b] [DecidablePred p] :
    Decidable (∀ i, p i) := decidable_of_iff _ up_to_iff

end FormalBounds

open scoped FormalBounds
