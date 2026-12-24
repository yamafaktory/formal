namespace SimpleElection

def size : Nat := 3
structure State where
  start : Nat → Bool
  promise : Nat → Nat → Bool
  leader : Nat → Bool
inductive Action where
  | send1a (p : Nat)
  | send1b (a p : Nat)
  | decide (p : Nat) (q : List Nat)
def init : State := ⟨fun _ => false, fun _ _ => false, fun _ => false⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .send1a p => { s with start := fun r => if r = p then true else s.start r }
  | .send1b a p => if s.start p = true ∧ (∀ r, s.promise a r = false) then
      { s with promise := fun b r => if b = a ∧ r = p then true else s.promise b r } else s
  | .decide p q => if quorum q ∧ (∀ a ∈ q, s.promise a p = true) then
      { s with leader := fun r => if r = p then true else s.leader r } else s
def safety (s : State) : Prop := ∀ p r, s.leader p = true → s.leader r = true → p = r

end SimpleElection
