import Formal.Temporal

namespace KStateRing

abbrev Node := Nat

structure State where
  n : Nat
  x : Node → Nat
  on : Bool

inductive Action where
  | start (n : Nat)
  | move (i : Node)
  | flip

def begun (n : Nat) : State := ⟨n, fun _ => 0, false⟩

def init : State := begun 0

def privileged (s : State) (i : Node) : Prop :=
  if i = 0 then s.x 0 = s.x (s.n - 1) else s.x i ≠ s.x (i - 1)

instance (s : State) (i : Node) : Decidable (privileged s i) := by
  unfold privileged; infer_instance

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .move i =>
    if i < s.n ∧ privileged s i then
      { s with x := fun j => if j = i then (if i = 0 then (if s.x 0 = s.n then 0 else s.x 0 + 1) else s.x (i - 1))
                             else s.x j }
    else s
  | .flip => { s with on := !s.on }

def one_privilege (s : State) : Prop :=
  ∀ i j, i < s.n → j < s.n → privileged s i → privileged s j → i = j

def low (s : State) : Prop :=
  ∀ u v, v < u → u < s.n → privileged s u → s.x v = s.x 0

def some_privilege (s : State) : Prop :=
  s.n = 0 ∨ ∃ u, u < s.n ∧ privileged s u

def moves (i : Node) (a : Action) : Prop := a = .move i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => ¬ privileged s t) (fun s => privileged s t)

end KStateRing
