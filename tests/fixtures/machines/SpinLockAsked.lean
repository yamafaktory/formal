import Formal.Temporal

namespace SpinLockAsked

abbrev Node := Nat

inductive Phase where
  | neutral
  | asking
  | waiting
  | critical
  deriving DecidableEq

structure State where
  n : Nat
  phase : Node → Phase
  held : Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Node)
  | wait (i : Node)
  | enter (i : Node)
  | leave (i : Node)

def begun (n : Nat) : State := ⟨n, fun _ => .neutral, 0⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.phase i = .neutral then
      { s with phase := fun j => if j = i then .asking else s.phase j }
    else s
  | .wait i =>
    if i < s.n ∧ s.phase i = .asking then
      { s with phase := fun j => if j = i then .waiting else s.phase j }
    else s
  | .enter i =>
    if i < s.n ∧ s.phase i = .waiting ∧ s.held = 0 then
      { s with phase := fun j => if j = i then .critical else s.phase j, held := 1 }
    else s
  | .leave i =>
    if i < s.n ∧ s.phase i = .critical then
      { s with phase := fun j => if j = i then .neutral else s.phase j, held := 0 }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.phase i = .critical → s.phase j = .critical → i = j

def moves (i : Node) (a : Action) : Prop := a = .ask i ∨ a = .wait i ∨ a = .enter i ∨ a = .leave i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.phase t = .asking) (fun s => s.phase t = .critical)

end SpinLockAsked
