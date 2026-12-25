import Formal.Temporal

namespace SzymanskiFlag

abbrev Thread := Nat

inductive Phase where
  | idle
  | door
  | stepping
  | looking
  | backing
  | waiting
  | raising
  | ordering
  | critical
  | leaving
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  flag : Thread → Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Thread)
  | pass (i : Thread)
  | stand (i : Thread)
  | some (i : Thread)
  | none (i : Thread)
  | back (i : Thread)
  | follow (i : Thread)
  | raise (i : Thread)
  | enter (i : Thread)
  | leave (i : Thread)
  | finish (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .idle, fun _ => 0⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with
        pc := fun u => if u = i then .door else s.pc u
        flag := fun u => if u = i then 1 else s.flag u }
    else s
  | .pass i =>
    if i < s.n ∧ s.pc i = .door ∧ (∀ j, j < s.n → s.flag j < 3) then
      { s with
        pc := fun u => if u = i then .stepping else s.pc u }
    else s
  | .stand i =>
    if i < s.n ∧ s.pc i = .stepping then
      { s with
        pc := fun u => if u = i then .looking else s.pc u
        flag := fun u => if u = i then 3 else s.flag u }
    else s
  | .some i =>
    if i < s.n ∧ s.pc i = .looking ∧ (∃ j, j < s.n ∧ s.flag j = 1) then
      { s with
        pc := fun u => if u = i then .backing else s.pc u }
    else s
  | .none i =>
    if i < s.n ∧ s.pc i = .looking ∧ (∀ j, j < s.n → s.flag j ≠ 1) then
      { s with
        pc := fun u => if u = i then .raising else s.pc u }
    else s
  | .back i =>
    if i < s.n ∧ s.pc i = .backing then
      { s with
        pc := fun u => if u = i then .waiting else s.pc u
        flag := fun u => if u = i then 2 else s.flag u }
    else s
  | .follow i =>
    if i < s.n ∧ s.pc i = .waiting ∧ (∃ j, j < s.n ∧ s.flag j = 4) then
      { s with
        pc := fun u => if u = i then .raising else s.pc u }
    else s
  | .raise i =>
    if i < s.n ∧ s.pc i = .raising then
      { s with
        pc := fun u => if u = i then .ordering else s.pc u
        flag := fun u => if u = i then 4 else s.flag u }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .ordering ∧ (∀ j, j < i → s.flag j < 2) then
      { s with
        pc := fun u => if u = i then .critical else s.pc u }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical ∧
        (∀ j, j < s.n → i < j → s.flag j < 2 ∨ 3 < s.flag j) then
      { s with
        pc := fun u => if u = i then .leaving else s.pc u }
    else s
  | .finish i =>
    if i < s.n ∧ s.pc i = .leaving then
      { s with
        pc := fun u => if u = i then .idle else s.pc u
        flag := fun u => if u = i then 0 else s.flag u }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Thread) (a : Action) : Prop :=
  a = .pass i ∨ a = .stand i ∨ a = .some i ∨ a = .none i ∨ a = .back i ∨ a = .follow i ∨
    a = .raise i ∨ a = .enter i ∨ a = .leave i ∨ a = .finish i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .door) (fun s => s.pc t = .critical)

end SzymanskiFlag
