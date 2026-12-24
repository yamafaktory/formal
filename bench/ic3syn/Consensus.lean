namespace Consensus

structure State where
  chosen : Nat → Bool
inductive Action where
  | choose (v : Nat)
def init : State := ⟨fun _ => false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .choose v => if ∀ w, s.chosen w = false then
      { s with chosen := fun w => if w = v then true else s.chosen w } else s
def safety (s : State) : Prop := ∀ v w, s.chosen v = true → s.chosen w = true → v = w

end Consensus
