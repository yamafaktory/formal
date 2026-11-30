namespace TwoPhaseCommitSafety

structure State where
  voteYes : Nat → Bool
  voteNo : Nat → Bool
  alive : Nat → Bool
  goCommit : Nat → Bool
  goAbort : Nat → Bool
  decideCommit : Nat → Bool
  decideAbort : Nat → Bool
  abortFlag : Bool

inductive Action where
  | vote1 (n : Nat)
  | vote2 (n : Nat)
  | fail (n : Nat)
  | go1
  | go2
  | commit (n : Nat)
  | abort (n : Nat)

def init : State :=
  ⟨fun _ => false, fun _ => false, fun _ => true, fun _ => false, fun _ => false, fun _ => false,
    fun _ => false, false⟩

open Classical in
noncomputable def step (s : State) : Action → State
  | .vote1 n =>
    if s.alive n = true ∧ s.voteNo n = false ∧ s.decideCommit n = false ∧ s.decideAbort n = false then
      { s with voteYes := fun x => if x = n then true else s.voteYes x }
    else s
  | .vote2 n =>
    if s.alive n = true ∧ s.voteYes n = false ∧ s.decideCommit n = false ∧ s.decideAbort n = false then
      { s with
        voteNo := fun x => if x = n then true else s.voteNo x
        abortFlag := true
        decideAbort := fun x => if x = n then true else s.decideAbort x }
    else s
  | .fail n =>
    if s.alive n = true then
      { s with alive := fun x => if x = n then false else s.alive x, abortFlag := true }
    else s
  | .go1 =>
    if (∀ n, s.goCommit n = false) ∧ (∀ n, s.goAbort n = false) ∧ (∀ n, s.voteYes n = true) then
      { s with goCommit := fun _ => true }
    else s
  | .go2 =>
    if (∀ n, s.goCommit n = false) ∧ (∀ n, s.goAbort n = false) ∧
        (∃ n, s.voteNo n = true ∨ s.alive n = false) then
      { s with goAbort := fun _ => true }
    else s
  | .commit n =>
    if s.alive n = true ∧ s.goCommit n = true then
      { s with decideCommit := fun x => if x = n then true else s.decideCommit x }
    else s
  | .abort n =>
    if s.alive n = true ∧ s.goAbort n = true then
      { s with decideAbort := fun x => if x = n then true else s.decideAbort x }
    else s

def agreement (s : State) : Prop := ∀ n m, s.decideCommit n = true → s.decideAbort m = false

def committed_all_yes (s : State) : Prop := ∀ n m, s.decideCommit n = true → s.voteYes m = true

end TwoPhaseCommitSafety
