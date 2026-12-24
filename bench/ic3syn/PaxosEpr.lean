namespace PaxosEpr

def size : Nat := 3
structure State where
  one_a : Nat → Bool
  one_b : Nat → Nat → Bool
  left_rnd : Nat → Nat → Bool
  proposal : Nat → Nat → Bool
  vote : Nat → Nat → Nat → Bool
  decision : Nat → Nat → Nat → Bool
inductive Action where
  | send1a (r : Nat)
  | joinRound (n r : Nat)
  | propose (r v : Nat) (q : List Nat)
  | proposeMax (r v maxr : Nat) (q : List Nat)
  | castVote (n v r : Nat)
  | decide (n r v : Nat) (q : List Nat)
def init : State :=
  ⟨fun _ => false, fun _ _ => false, fun _ _ => false, fun _ _ => false, fun _ _ _ => false,
    fun _ _ _ => false⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .send1a r => { s with one_a := fun b => if b = r then true else s.one_a b }
  | .joinRound n r => if s.one_a r = true ∧ s.left_rnd n r = false then
      { s with one_b := fun m b => if m = n ∧ b = r then true else s.one_b m b,
               left_rnd := fun m b => if m = n ∧ b < r then true else s.left_rnd m b } else s
  | .propose r v q => if quorum q ∧ (∀ n ∈ q, s.one_b n r = true) ∧
        (∀ w, s.proposal r w = false) ∧ (∀ n ∈ q, ∀ m w, m < r → s.vote n m w = false) then
      { s with proposal := fun b w => if b = r ∧ w = v then true else s.proposal b w } else s
  | .proposeMax r v maxr q => if quorum q ∧ (∀ n ∈ q, s.one_b n r = true) ∧
        (∀ w, s.proposal r w = false) ∧ maxr < r ∧ (∃ n ∈ q, s.vote n maxr v = true) ∧
        (∀ n ∈ q, ∀ m w, m < r → s.vote n m w = true → m ≤ maxr) then
      { s with proposal := fun b w => if b = r ∧ w = v then true else s.proposal b w } else s
  | .castVote n v r => if s.left_rnd n r = false ∧ s.proposal r v = true then
      { s with vote := fun m b w => if m = n ∧ b = r ∧ w = v then true else s.vote m b w } else s
  | .decide n r v q => if quorum q ∧ (∀ m ∈ q, s.vote m r v = true) then
      { s with decision :=
          fun m b w => if m = n ∧ b = r ∧ w = v then true else s.decision m b w } else s
def safety (s : State) : Prop :=
  ∀ n1 n2 r1 r2 v1 v2, s.decision n1 r1 v1 = true → s.decision n2 r2 v2 = true → v1 = v2

end PaxosEpr
