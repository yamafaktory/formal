import Formal.Temporal

namespace BurnsLynch

abbrev Thread := Nat

inductive Phase where
  | idle
  | clearing
  | waiting
  | raising
  | checking
  | settled
  | critical
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  flag : Thread → Bool

inductive Action where
  | start (n : Nat)
  | ask (i : Thread)
  | clear (i : Thread)
  | pass (i : Thread)
  | raise (i : Thread)
  | retry (i : Thread)
  | settle (i : Thread)
  | enter (i : Thread)
  | leave (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .idle, fun _ => false⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with
        pc := fun u => if u = i then .clearing else s.pc u }
    else s
  | .clear i =>
    if i < s.n ∧ s.pc i = .clearing then
      { s with
        pc := fun u => if u = i then .waiting else s.pc u
        flag := fun u => if u = i then false else s.flag u }
    else s
  | .pass i =>
    if i < s.n ∧ s.pc i = .waiting ∧ (∀ j, j < i → s.flag j = false) then
      { s with
        pc := fun u => if u = i then .raising else s.pc u }
    else s
  | .raise i =>
    if i < s.n ∧ s.pc i = .raising then
      { s with
        pc := fun u => if u = i then .checking else s.pc u
        flag := fun u => if u = i then true else s.flag u }
    else s
  | .retry i =>
    if i < s.n ∧ s.pc i = .checking ∧ (∃ j, j < i ∧ s.flag j = true) then
      { s with
        pc := fun u => if u = i then .clearing else s.pc u }
    else s
  | .settle i =>
    if i < s.n ∧ s.pc i = .checking ∧ (∀ j, j < i → s.flag j = false) then
      { s with
        pc := fun u => if u = i then .settled else s.pc u }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .settled ∧ (∀ j, j < s.n → i < j → s.flag j = false) then
      { s with
        pc := fun u => if u = i then .critical else s.pc u }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with
        pc := fun u => if u = i then .idle else s.pc u
        flag := fun u => if u = i then false else s.flag u }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Thread) (a : Action) : Prop :=
  a = .clear i ∨ a = .pass i ∨ a = .raise i ∨ a = .retry i ∨ a = .settle i ∨ a = .enter i ∨
    a = .leave i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .clearing) (fun s => s.pc t = .critical)

end BurnsLynch
