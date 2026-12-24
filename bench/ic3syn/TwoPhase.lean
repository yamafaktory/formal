namespace TwoPhase

def size : Nat := 3
inductive Phase where
  | working | prepared | committed | aborted
  deriving DecidableEq
inductive Manager where
  | init | committed | aborted
  deriving DecidableEq
structure State where
  rm : Nat → Phase
  tm : Manager
  tmPrepared : Nat → Bool
  preparedMsg : Nat → Bool
  commitMsg : Bool
  abortMsg : Bool
inductive Action where
  | tmRcvPrepared (r : Nat)
  | tmCommit
  | tmAbort
  | rmPrepare (r : Nat)
  | rmChooseToAbort (r : Nat)
  | rmRcvCommitMsg (r : Nat)
  | rmRcvAbortMsg (r : Nat)
def init : State :=
  ⟨fun _ => .working, .init, fun _ => false, fun _ => false, false, false⟩
def step (s : State) : Action → State
  | .tmRcvPrepared r => if s.tm = .init ∧ s.preparedMsg r = true then
      { s with tmPrepared := fun q => if q = r then true else s.tmPrepared q } else s
  | .tmCommit => if s.tm = .init ∧ (∀ r < size, s.tmPrepared r = true) then
      { s with tm := .committed, commitMsg := true } else s
  | .tmAbort => if s.tm = .init then { s with tm := .aborted, abortMsg := true } else s
  | .rmPrepare r => if r < size ∧ s.rm r = .working then
      { s with rm := fun q => if q = r then .prepared else s.rm q,
               preparedMsg := fun q => if q = r then true else s.preparedMsg q } else s
  | .rmChooseToAbort r => if r < size ∧ s.rm r = .working then
      { s with rm := fun q => if q = r then .aborted else s.rm q } else s
  | .rmRcvCommitMsg r => if r < size ∧ s.commitMsg = true then
      { s with rm := fun q => if q = r then .committed else s.rm q } else s
  | .rmRcvAbortMsg r => if r < size ∧ s.abortMsg = true then
      { s with rm := fun q => if q = r then .aborted else s.rm q } else s
def consistent (s : State) : Prop := ∀ r q, ¬(s.rm r = .aborted ∧ s.rm q = .committed)

end TwoPhase
