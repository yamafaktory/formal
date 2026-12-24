namespace ToyConsensusEpr

def size : Nat := 3
structure State where
  voted : Nat → Bool
  vote : Nat → Nat → Bool
  decided : Nat → Bool
inductive Action where
  | castVote (n v : Nat)
  | decide (v : Nat) (q : List Nat)
def init : State := ⟨fun _ => false, fun _ _ => false, fun _ => false⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .castVote n v => if s.voted n = false then
      { s with vote := fun a b => if a = n ∧ b = v then true else s.vote a b,
               voted := fun a => if a = n then true else s.voted a } else s
  | .decide v q => if quorum q ∧ (∀ n ∈ q, s.vote n v = true) then
      { s with decided := fun w => if w = v then true else s.decided w } else s
def safety (s : State) : Prop := ∀ v w, s.decided v = true → s.decided w = true → v = w

end ToyConsensusEpr
