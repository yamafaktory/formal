namespace HoleSecond
structure State where
  yes : Nat → Nat → Bool
  no : Nat → Nat → Bool
  anyNo : Nat → Bool
  goCommit : Nat → Bool
  goAbort : Nat → Bool
inductive Action where
  | voteYes (n r : Nat)
  | voteNo (n r : Nat)
  | decideCommit (r : Nat)
  | decideAbort (r : Nat)
def init : State := ⟨fun _ _ => false, fun _ _ => false, fun _ => false, fun _ => false, fun _ => false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .voteYes n r => if s.no r n = false then { s with yes := fun x y => if x = r ∧ y = n then true else s.yes x y } else s
  | .voteNo n r => if s.yes r n = false then { s with no := fun x y => if x = r ∧ y = n then true else s.no x y, anyNo := fun x => if x = r then true else s.anyNo x } else s
  | .decideCommit r => if ∀ n, s.yes r n = true then { s with goCommit := fun x => if x = r then true else s.goCommit x } else s
  | .decideAbort r => if s.anyNo r = true then { s with goAbort := fun x => if x = r then true else s.goAbort x } else s
def agree (s : State) : Prop := ∀ r, ¬ (s.goCommit r = true ∧ s.goAbort r = true)
end HoleSecond
