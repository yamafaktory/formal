namespace TwoPhaseSmall

abbrev Rm := Fin 3

def index (r : Rm) : Nat := r.val

inductive RmState where
  | working
  | prepared
  | committed
  | aborted
  deriving DecidableEq

inductive TmState where
  | init
  | committed
  | aborted
  deriving DecidableEq

structure State where
  n : Nat
  rmState : Rm → RmState
  tmState : TmState
  tmPrepared : Rm → Bool
  preparedSent : Rm → Bool
  commitSent : Bool
  abortSent : Bool

inductive Action where
  | start (n : Nat)
  | tmRcvPrepared (r : Rm)
  | tmCommit
  | tmAbort
  | rmPrepare (r : Rm)
  | rmChooseToAbort (r : Rm)
  | rmRcvCommit (r : Rm)
  | rmRcvAbort (r : Rm)

def init : State := ⟨3, fun _ => .working, .init, fun _ => false, fun _ => false, false, false⟩

def step (s : State) : Action → State
  | .start n => if s.n = 0 then { s with n := n } else s
  | .tmRcvPrepared r =>
    if s.tmState = .init ∧ s.preparedSent r = true then
      { s with tmPrepared := fun x => if x = r then true else s.tmPrepared x }
    else s
  | .tmCommit =>
    if 0 < s.n ∧ s.tmState = .init ∧ (∀ r, index r < s.n → s.tmPrepared r = true) then
      { s with tmState := .committed, commitSent := true }
    else s
  | .tmAbort =>
    if 0 < s.n ∧ s.tmState = .init then { s with tmState := .aborted, abortSent := true } else s
  | .rmPrepare r =>
    if index r < s.n ∧ s.rmState r = .working then
      { s with
        rmState := fun x => if x = r then .prepared else s.rmState x
        preparedSent := fun x => if x = r then true else s.preparedSent x }
    else s
  | .rmChooseToAbort r =>
    if index r < s.n ∧ s.rmState r = .working then
      { s with rmState := fun x => if x = r then .aborted else s.rmState x }
    else s
  | .rmRcvCommit r =>
    if index r < s.n ∧ s.commitSent = true then
      { s with rmState := fun x => if x = r then .committed else s.rmState x }
    else s
  | .rmRcvAbort r =>
    if index r < s.n ∧ s.abortSent = true then
      { s with rmState := fun x => if x = r then .aborted else s.rmState x }
    else s

def Action.samples : List Action :=
  [.tmCommit, .tmAbort] ++ (List.finRange 3).flatMap fun r =>
    [.tmRcvPrepared r, .rmPrepare r, .rmChooseToAbort r, .rmRcvCommit r, .rmRcvAbort r]

def depth : Nat := 60

def consistent (s : State) : Prop := ∀ a b, s.rmState a = .aborted → s.rmState b ≠ .committed

end TwoPhaseSmall
