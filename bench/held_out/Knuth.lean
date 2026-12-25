import Formal.Temporal

namespace Knuth

abbrev Thread := Nat

inductive Phase where
  | idle
  | scanning
  | choosing
  | checking
  | raising
  | taking
  | critical
  | leaving
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  control : Thread → Nat
  k : Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Thread)
  | pass (i : Thread)
  | choose (i : Thread)
  | retry (i : Thread)
  | again (i : Thread)
  | settle (i : Thread)
  | enter (i : Thread)
  | leave (i : Thread)
  | finish (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .idle, fun _ => 0, 0⟩

def init : State := begun 0

/-- The threads that a scan down from `k`, around the end, meets before `i`. -/
abbrev before (s : State) (j i : Nat) : Prop :=
  if i ≤ s.k then i < j ∧ j ≤ s.k else j ≤ s.k ∨ i < j

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with
        pc := fun u => if u = i then .scanning else s.pc u
        control := fun u => if u = i then 1 else s.control u }
    else s
  | .pass i =>
    if i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → before s j i → s.control j = 0) then
      { s with
        pc := fun u => if u = i then .choosing else s.pc u }
    else s
  | .choose i =>
    if i < s.n ∧ s.pc i = .choosing then
      { s with
        pc := fun u => if u = i then .checking else s.pc u
        control := fun u => if u = i then 2 else s.control u }
    else s
  | .retry i =>
    if i < s.n ∧ s.pc i = .checking ∧ (∃ j, j < s.n ∧ j ≠ i ∧ s.control j = 2) then
      { s with
        pc := fun u => if u = i then .raising else s.pc u }
    else s
  | .again i =>
    if i < s.n ∧ s.pc i = .raising then
      { s with
        pc := fun u => if u = i then .scanning else s.pc u
        control := fun u => if u = i then 1 else s.control u }
    else s
  | .settle i =>
    if i < s.n ∧ s.pc i = .checking ∧ (∀ j, j < s.n → j ≠ i → s.control j ≠ 2) then
      { s with
        pc := fun u => if u = i then .taking else s.pc u }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .taking then
      { s with
        pc := fun u => if u = i then .critical else s.pc u
        k := i }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with
        pc := fun u => if u = i then .leaving else s.pc u
        k := if i = 0 then s.n - 1 else i - 1 }
    else s
  | .finish i =>
    if i < s.n ∧ s.pc i = .leaving then
      { s with
        pc := fun u => if u = i then .idle else s.pc u
        control := fun u => if u = i then 0 else s.control u }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Thread) (a : Action) : Prop :=
  a = .pass i ∨ a = .choose i ∨ a = .retry i ∨ a = .again i ∨ a = .settle i ∨ a = .enter i ∨
    a = .leave i ∨ a = .finish i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .scanning) (fun s => s.pc t = .critical)

end Knuth
