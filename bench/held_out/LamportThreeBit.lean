import Formal.Temporal

namespace LamportThreeBit

abbrev Thread := Nat

inductive Phase where
  | idle
  | raising
  | reading
  | scanning
  | checking
  | critical
  | hiding
  | closing
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  x : Thread → Bool
  y : Thread → Bool
  z : Thread → Bool
  f : Thread → Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Thread)
  | raise (i : Thread)
  | read (i : Thread) (f : Thread)
  | hide (i : Thread)
  | low (i : Thread)
  | high (i : Thread)
  | retry (i : Thread)
  | enter (i : Thread)
  | leave (i : Thread)
  | lower (i : Thread)
  | close (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .idle, fun _ => false, fun _ => false, fun _ => false, fun _ => 0⟩

def init : State := begun 0

/-- The places from `a` up to `b`, without `b`, around the end. -/
abbrev within (a b j : Nat) : Prop :=
  if a ≤ b then a ≤ j ∧ j < b else a ≤ j ∨ j < b

/-- `CG` of the paper: the bit of `j` differs from the one of the thread before it that takes part,
or `j` is the first one and its bit equals the one of the last. -/
def changes (s : State) (j : Nat) : Prop :=
  (∃ p, p < j ∧ s.y p = true ∧ (∀ q, q < j → p < q → s.y q = false) ∧ s.z j ≠ s.z p) ∨
    ((∀ q, q < j → s.y q = false) ∧
      ∃ m, m < s.n ∧ s.y m = true ∧ (∀ q, q < s.n → m < q → s.y q = false) ∧ s.z j = s.z m)

instance (s : State) (j : Nat) : Decidable (changes s j) := by
  unfold changes; infer_instance

abbrev first (s : State) (f : Nat) : Prop :=
  f < s.n ∧ s.y f = true ∧ changes s f ∧ ∀ j, j < f → s.y j = true → ¬ changes s j

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with
        pc := fun u => if u = i then .raising else s.pc u
        y := fun u => if u = i then true else s.y u }
    else s
  | .raise i =>
    if i < s.n ∧ s.pc i = .raising then
      { s with
        pc := fun u => if u = i then .reading else s.pc u
        x := fun u => if u = i then true else s.x u }
    else s
  | .read i f =>
    if i < s.n ∧ s.pc i = .reading ∧ first s f then
      { s with
        pc := fun u => if u = i then .scanning else s.pc u
        f := fun u => if u = i then f else s.f u }
    else s
  | .hide i =>
    if i < s.n ∧ s.pc i = .scanning ∧ (∃ j, j < s.n ∧ within (s.f i) i j ∧ s.y j = true) then
      { s with
        pc := fun u => if u = i then .reading else s.pc u
        x := fun u => if u = i then false else s.x u }
    else s
  | .low i =>
    if i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧
        s.x i = false then
      { s with
        pc := fun u => if u = i then .raising else s.pc u }
    else s
  | .high i =>
    if i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → within (s.f i) i j → s.y j = false) ∧
        s.x i = true then
      { s with
        pc := fun u => if u = i then .checking else s.pc u }
    else s
  | .retry i =>
    if i < s.n ∧ s.pc i = .checking ∧
        (∃ j, j < s.n ∧ j ≠ i ∧ ¬ within (s.f i) i j ∧ s.x j = true) then
      { s with
        pc := fun u => if u = i then .reading else s.pc u }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .checking ∧
        (∀ j, j < s.n → j ≠ i → ¬ within (s.f i) i j → s.x j = false) then
      { s with
        pc := fun u => if u = i then .critical else s.pc u }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with
        pc := fun u => if u = i then .hiding else s.pc u
        z := fun u => if u = i then !s.z i else s.z u }
    else s
  | .lower i =>
    if i < s.n ∧ s.pc i = .hiding then
      { s with
        pc := fun u => if u = i then .closing else s.pc u
        x := fun u => if u = i then false else s.x u }
    else s
  | .close i =>
    if i < s.n ∧ s.pc i = .closing then
      { s with
        pc := fun u => if u = i then .idle else s.pc u
        y := fun u => if u = i then false else s.y u }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Thread) (a : Action) : Prop :=
  a = .raise i ∨ (∃ f, a = .read i f) ∨ a = .hide i ∨ a = .low i ∨ a = .high i ∨ a = .retry i ∨
    a = .enter i ∨ a = .leave i ∨ a = .lower i ∨ a = .close i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .raising) (fun s => s.pc t = .critical)

end LamportThreeBit
