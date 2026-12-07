namespace QuorumLeaderElection
def size : Nat := 3
structure State where
  isleader : Nat → Bool
  voted : Nat → Option Nat
inductive Action where
  | vote (i j : Nat)
  | becomeLeader (i : Nat) (q : List Nat)
def init : State := ⟨fun _ => false, fun _ => none⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .vote i j => if i < size ∧ j < size ∧ s.voted i = none then
      { s with voted := fun k => if k = i then some j else s.voted k } else s
  | .becomeLeader i q => if i < size ∧ quorum q ∧ (∀ v ∈ q, s.voted v = some i) then
      { s with isleader := fun k => if k = i then true else s.isleader k } else s
def inv (s : State) : Prop := ∀ i j, s.isleader i = true → s.isleader j = true → i = j

end QuorumLeaderElection
