namespace ToyConsensusForall

def size : Nat := 3
structure State where
  vote : Nat → Option Nat
  voted : Nat → Bool
  decided : Nat → Bool
inductive Action where
  | castVote (i v : Nat)
  | decide (v : Nat) (q : List Nat)
def init : State := ⟨fun _ => none, fun _ => false, fun _ => false⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .castVote i v => if s.voted i = false then
      { s with vote := fun n => if n = i then some v else s.vote n,
               voted := fun n => if n = i then true else s.voted n } else s
  | .decide v q => if quorum q ∧ (∀ n ∈ q, s.vote n = some v) then
      { s with decided := fun w => if w = v then true else s.decided w } else s
def safety (s : State) : Prop := ∀ v w, s.decided v = true → s.decided w = true → v = w

end ToyConsensusForall
