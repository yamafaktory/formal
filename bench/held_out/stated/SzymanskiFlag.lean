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

def flags (s : State) : Prop :=
  ∀ u, (s.pc u = .idle → s.flag u = 0) ∧ (s.pc u = .door → s.flag u = 1) ∧
    (s.pc u = .stepping → s.flag u = 1) ∧ (s.pc u = .looking → s.flag u = 3) ∧
    (s.pc u = .backing → s.flag u = 3) ∧ (s.pc u = .waiting → s.flag u = 2) ∧
    (s.pc u = .raising → s.flag u = 2 ∨ s.flag u = 3) ∧ (s.pc u = .ordering → s.flag u = 4) ∧
    (s.pc u = .critical → s.flag u = 4) ∧ (s.pc u = .leaving → s.flag u = 4)

def below (s : State) : Prop :=
  ∀ u, s.pc u ≠ .idle → u < s.n

def noStep (s : State) : Prop :=
  ∀ u w, s.flag w = 4 ∨ s.pc w = .raising → s.pc u ≠ .stepping

def after (s : State) : Prop :=
  ∀ u w, u < w → (s.pc w = .critical ∨ s.pc w = .leaving) → s.flag u < 2

def follows (s : State) : Prop :=
  ∀ u w, s.flag u = 2 ∨ s.flag u = 3 → s.pc w ≠ .leaving

def four (s : State) : Prop :=
  ∀ u, s.flag u = 4 → s.pc u = .ordering ∨ s.pc u = .critical ∨ s.pc u = .leaving

def held (s : State) : Prop :=
  ∀ u, s.pc u = .raising → s.flag u = 2 → ∃ w, s.pc w = .ordering ∨ s.pc w = .critical

def shut (s : State) : Prop :=
  ∀ u, (s.pc u = .raising ∨ s.pc u = .ordering ∨ s.pc u = .critical ∨ s.pc u = .leaving) →
    ∃ w, w < s.n ∧ 3 ≤ s.flag w

def moving (s : State) : Prop :=
  ∀ u, (s.pc u = .waiting ∨ s.pc u = .backing) →
    ∃ w, s.pc w ≠ .idle ∧ s.pc w ≠ .waiting ∧ s.pc w ≠ .backing

def left_ : Phase → Nat
  | .door => 7 | .stepping => 6 | .looking => 5 | .backing => 4 | .waiting => 3 | .raising => 2
  | .ordering => 1 | _ => 0

def shutting : Phase → Nat
  | .stepping => 9 | .looking => 8 | .backing => 7 | .waiting => 6 | .raising => 5
  | .ordering => 4 | .critical => 3 | .leaving => 2 | .idle => 1 | .door => 0

def opening : Phase → Nat
  | .idle => 9 | .door => 8 | .stepping => 7 | .looking => 6 | .backing => 5 | .waiting => 4
  | .raising => 3 | .ordering => 2 | .critical => 1 | .leaving => 0

def served.measure (t : Thread) (s : State) : Nat × Nat × Nat :=
  if (s.pc t = .door ∨ s.pc t = .stepping) ∧ ¬ ∃ u, u < s.n ∧
      (s.pc u = .raising ∨ s.pc u = .ordering ∨ s.pc u = .critical ∨ s.pc u = .leaving) then
    (left_ (s.pc t), 0, Temporal.total (fun u => opening (s.pc u)) s.n)
  else if s.pc t = .waiting ∧ ¬ ∃ u, u < s.n ∧ s.flag u = 4 then
    (left_ (s.pc t), 1, Temporal.total (fun u => opening (s.pc u)) s.n)
  else if s.pc t = .door ∨ s.pc t = .stepping then
    (left_ (s.pc t), 1, Temporal.total (fun u => shutting (s.pc u)) s.n)
  else (left_ (s.pc t), 0, Temporal.total (fun u => shutting (s.pc u)) s.n)

end SzymanskiFlag
