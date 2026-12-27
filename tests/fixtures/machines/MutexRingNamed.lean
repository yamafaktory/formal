import Formal.Temporal

namespace MutexRingNamed

abbrev Node := Nat

inductive Phase where
  | neutral
  | waiting
  | critical
  deriving DecidableEq

structure State where
  n : Nat
  phase : Node → Phase
  token : Nat
  limit : Nat

inductive Action where
  | start (n : Nat)
  | wait (i : Node)
  | enter (i : Node)
  | leave (i : Node)

def begun (n : Nat) : State := ⟨n, fun _ => .neutral, 0, 3⟩

def init : State := begun 0

def next (n i : Nat) : Nat := if i + 1 = n then 0 else i + 1

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .wait i =>
    if i < s.n ∧ s.phase i = .neutral ∧ s.token ≠ i then
      { s with phase := fun j => if j = i then .waiting else s.phase j }
    else s
  | .enter i =>
    if i < s.n ∧ s.phase i ≠ .critical ∧ s.token = i then
      { s with phase := fun j => if j = i then .critical else s.phase j }
    else s
  | .leave i =>
    if i < s.n ∧ s.phase i = .critical then
      { s with
        phase := fun j => if j = i then .neutral else s.phase j
        token := next s.n i }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.phase i = .critical → s.phase j = .critical → i = j

def critical_has_token (s : State) : Prop :=
  ∀ i, s.phase i = .critical → i < s.n ∧ s.token = i

def never_critical (s : State) : Prop := ∀ i, s.phase i ≠ .critical

def asks (i : Node) (s : State) : Prop := s.phase i = .waiting

def served : Prop :=
  ∀ n a, a < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (fun a => a = .wait u ∨ a = .enter u ∨ a = .leave u) run)
      (asks a) (fun s => s.phase a = .critical)

end MutexRingNamed
