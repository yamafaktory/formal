import Formal.Temporal

namespace AravindAlt

abbrev Thread := Nat

inductive Phase where
  | idle
  | entering
  | waiting
  | staging
  | checking
  | critical
  | resetting
  | lowering
  | closing
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  flag : Thread → Bool
  stage : Thread → Bool
  date : Thread → Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Thread)
  | unstage (i : Thread)
  | pass (i : Thread)
  | raise (i : Thread)
  | retry (i : Thread)
  | enter (i : Thread)
  | leave (i : Thread) (d : Nat)
  | reset (i : Thread)
  | lower (i : Thread)
  | close (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .idle, fun _ => false, fun _ => false, fun u => u⟩

def init : State := begun 0

abbrev largest (s : State) (d : Nat) : Prop :=
  (∀ j, j < s.n → s.date j ≤ d) ∧ ∃ j, j < s.n ∧ s.date j = d

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with
        pc := fun u => if u = i then .entering else s.pc u
        flag := fun u => if u = i then true else s.flag u }
    else s
  | .unstage i =>
    if i < s.n ∧ s.pc i = .entering then
      { s with
        pc := fun u => if u = i then .waiting else s.pc u
        stage := fun u => if u = i then false else s.stage u }
    else s
  | .pass i =>
    if i < s.n ∧ s.pc i = .waiting ∧
        (∀ j, j < s.n → j ≠ i → (s.flag j = false ∨ (s.date i < s.date j ∧ s.stage j = false))) then
      { s with
        pc := fun u => if u = i then .staging else s.pc u }
    else s
  | .raise i =>
    if i < s.n ∧ s.pc i = .staging then
      { s with
        pc := fun u => if u = i then .checking else s.pc u
        stage := fun u => if u = i then true else s.stage u }
    else s
  | .retry i =>
    if i < s.n ∧ s.pc i = .checking ∧ (∃ j, j < s.n ∧ j ≠ i ∧ s.stage j = true) then
      { s with
        pc := fun u => if u = i then .entering else s.pc u }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .checking ∧ (∀ j, j < s.n → j ≠ i → s.stage j = false) then
      { s with
        pc := fun u => if u = i then .critical else s.pc u }
    else s
  | .leave i d =>
    if i < s.n ∧ s.pc i = .critical ∧ largest s d then
      { s with
        pc := fun u => if u = i then .resetting else s.pc u
        date := fun u => if u = i then d + 1 else s.date u }
    else s
  | .reset i =>
    if i < s.n ∧ s.pc i = .resetting then
      { s with
        pc := fun u => if u = i then .lowering else s.pc u
        date := if 2 * s.n ≤ s.date i + 1 then fun u => u else s.date }
    else s
  | .lower i =>
    if i < s.n ∧ s.pc i = .lowering then
      { s with
        pc := fun u => if u = i then .closing else s.pc u
        stage := fun u => if u = i then false else s.stage u }
    else s
  | .close i =>
    if i < s.n ∧ s.pc i = .closing then
      { s with
        pc := fun u => if u = i then .idle else s.pc u
        flag := fun u => if u = i then false else s.flag u }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Thread) (a : Action) : Prop :=
  a = .unstage i ∨ a = .pass i ∨ a = .raise i ∨ a = .retry i ∨ a = .enter i ∨
    (∃ d, a = .leave i d) ∨ a = .reset i ∨ a = .lower i ∨ a = .close i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .entering) (fun s => s.pc t = .critical)

end AravindAlt
