namespace MajoritysetLeaderElection

def size : Nat := 3
structure State where
  vote : Nat → Nat → Bool
  leader : Nat → Bool
  voters : Nat → Nat → Bool
inductive Action where
  | voting (a b : Nat)
  | receiveVote (voter n : Nat)
  | becomeLeader (n : Nat) (q : List Nat)
def init : State := ⟨fun _ _ => false, fun _ => false, fun _ _ => false⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .voting a b => if ∀ c, s.vote a c = false then
      { s with vote := fun x y => if x = a ∧ y = b then true else s.vote x y } else s
  | .receiveVote voter n => if s.vote voter n = true ∧ s.voters n voter = false then
      { s with voters := fun x y => if x = n ∧ y = voter then true else s.voters x y } else s
  | .becomeLeader n q => if quorum q ∧ (∀ m ∈ q, s.voters n m = true) then
      { s with leader := fun x => if x = n then true else s.leader x } else s
def safety (s : State) : Prop := ∀ x y, s.leader x = true → s.leader y = true → x = y

end MajoritysetLeaderElection
