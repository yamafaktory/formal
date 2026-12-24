namespace NaiveConsensus

def size : Nat := 3
structure State where
  vote : Nat → Nat → Bool
  decide : List Nat → Nat → Bool
  decision : Nat → Bool
inductive Action where
  | castVote (n v : Nat)
  | collectVotes (q : List Nat) (v : Nat)
  | learnValue (q : List Nat) (v : Nat)
def init : State := ⟨fun _ _ => false, fun _ _ => false, fun _ => false⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .castVote n v => if ∀ w, s.vote n w = false then
      { s with vote := fun a b => if a = n ∧ b = v then true else s.vote a b } else s
  | .collectVotes q v => if quorum q ∧ (∀ n ∈ q, s.vote n v = true) then
      { s with decide := fun r w => if r = q ∧ w = v then true else s.decide r w } else s
  | .learnValue q v => if s.decide q v = true then
      { s with decision := fun w => if w = v then true else s.decision w } else s
def safety (s : State) : Prop := ∀ v w, s.decision v = true → s.decision w = true → v = w

end NaiveConsensus
