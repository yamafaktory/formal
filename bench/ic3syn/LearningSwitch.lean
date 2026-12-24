namespace LearningSwitch

structure State where
  table : Nat → Nat → Nat → Bool
  pending : Nat → Nat → Nat → Nat → Bool
inductive Action where
  | newPacket (ps pd : Nat)
  | forward (ps pd sw0 sw1 kept : Nat)
def init : State := ⟨fun _ a b => decide (a = b), fun _ _ _ _ => false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .newPacket ps pd =>
      { s with pending := fun a b c d =>
          if a = ps ∧ b = pd ∧ c = ps ∧ d = ps then true else s.pending a b c d }
  | .forward ps pd sw0 sw1 kept => if s.pending ps pd sw0 sw1 = true then
      { pending := fun a b c d =>
          if a = ps ∧ b = pd ∧ c = sw1 then true
          else if a = kept then s.pending a b c d else false,
        table := fun p a b =>
          if ps ≠ sw1 ∧ (∀ w, w ≠ sw1 → s.table ps sw1 w = false) ∧
            p = ps ∧ s.table ps a sw1 = true ∧ s.table ps sw0 b = true then true
          else s.table p a b } else s
def reflexive (s : State) : Prop := ∀ t x, s.table t x x = true
def transitive (s : State) : Prop :=
  ∀ t x y z, s.table t x y = true → s.table t y z = true → s.table t x z = true
def antisymmetric (s : State) : Prop :=
  ∀ t x y, s.table t x y = true → s.table t y x = true → x = y
def linear (s : State) : Prop :=
  ∀ t x y z, s.table t x y = true → s.table t x z = true →
    s.table t y z = true ∨ s.table t z y = true

end LearningSwitch
