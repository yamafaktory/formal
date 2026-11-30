namespace CommitWeakAbort
structure State where
  yes : Nat → Bool
  no : Nat → Bool
  commit : Nat → Bool
  abort : Nat → Bool
  goCommit : Bool
  goAbort : Bool
  anyNo : Bool
inductive Action where
  | voteYes (n : Nat)
  | voteNo (n : Nat)
  | decideCommit
  | decideAbort
  | commit (n : Nat)
  | abort (n : Nat)
def init : State := ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false, false, false, false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .voteYes n => if s.no n = false ∧ s.commit n = false ∧ s.abort n = false then { s with yes := fun x => if x = n then true else s.yes x } else s
  | .voteNo n => if s.yes n = false ∧ s.commit n = false ∧ s.abort n = false then { s with no := fun x => if x = n then true else s.no x, abort := fun x => if x = n then true else s.abort x, anyNo := true } else s
  | .decideCommit => if (∀ n, s.yes n = true) ∧ s.goAbort = false then { s with goCommit := true } else s
  | .decideAbort => if s.anyNo = true then { s with goAbort := true } else s
  | .commit n => if s.goCommit = true then { s with commit := fun x => if x = n then true else s.commit x } else s
  | .abort n => if s.goAbort = true then { s with abort := fun x => if x = n then true else s.abort x } else s
def agree (s : State) : Prop := ∀ a b, ¬ (s.commit a = true ∧ s.abort b = true)
end CommitWeakAbort
