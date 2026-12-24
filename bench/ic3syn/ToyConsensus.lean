namespace ToyConsensus

def size : Nat := 3
structure State where
  vote : Nat → Option Nat
  decision : Nat → Bool
inductive Action where
  | castVote (i v : Nat)
  | decide (v : Nat) (q : List Nat)
def init : State := ⟨fun _ => none, fun _ => false⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .castVote i v => if s.vote i = none then
      { s with vote := fun n => if n = i then some v else s.vote n } else s
  | .decide v q => if quorum q ∧ (∀ n ∈ q, s.vote n = some v) then
      { s with decision := fun w => if w = v then true else s.decision w } else s
def safety (s : State) : Prop := ∀ v w, s.decision v = true → s.decision w = true → v = w

end ToyConsensus
