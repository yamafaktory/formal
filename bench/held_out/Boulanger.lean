import Formal.Temporal

namespace Boulanger

abbrev Thread := Nat

inductive Phase where
  | idle
  | raising
  | choosing
  | writing
  | lowering
  | waiting
  | critical
  | leaving
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  flag : Thread → Bool
  num : Thread → Nat
  most : Thread → Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Thread)
  | flip (i : Thread)
  | raise (i : Thread)
  | choose (i : Thread) (m : Nat)
  | scribble (i : Thread) (k : Nat)
  | number (i : Thread)
  | wave (i : Thread)
  | lower (i : Thread)
  | enter (i : Thread)
  | leave (i : Thread)
  | smudge (i : Thread) (k : Nat)
  | finish (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .idle, fun _ => false, fun _ => 0, fun _ => 0⟩

def init : State := begun 0

abbrev largest (s : State) (i m : Nat) : Prop :=
  (∀ j, j < s.n → j ≠ i → s.num j ≤ m) ∧ (m = 0 ∨ ∃ j, j < s.n ∧ j ≠ i ∧ s.num j = m)

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with
        pc := fun u => if u = i then .raising else s.pc u }
    else s
  | .flip i =>
    if i < s.n ∧ s.pc i = .raising then
      { s with
        flag := fun u => if u = i then !s.flag i else s.flag u }
    else s
  | .raise i =>
    if i < s.n ∧ s.pc i = .raising then
      { s with
        pc := fun u => if u = i then .choosing else s.pc u
        flag := fun u => if u = i then true else s.flag u }
    else s
  | .choose i m =>
    if i < s.n ∧ s.pc i = .choosing ∧ largest s i m then
      { s with
        pc := fun u => if u = i then .writing else s.pc u
        most := fun u => if u = i then m else s.most u }
    else s
  | .scribble i k =>
    if i < s.n ∧ s.pc i = .writing then
      { s with
        num := fun u => if u = i then k else s.num u }
    else s
  | .number i =>
    if i < s.n ∧ s.pc i = .writing then
      { s with
        pc := fun u => if u = i then .lowering else s.pc u
        num := fun u => if u = i then s.most i + 1 else s.num u }
    else s
  | .wave i =>
    if i < s.n ∧ s.pc i = .lowering then
      { s with
        flag := fun u => if u = i then !s.flag i else s.flag u }
    else s
  | .lower i =>
    if i < s.n ∧ s.pc i = .lowering then
      { s with
        pc := fun u => if u = i then .waiting else s.pc u
        flag := fun u => if u = i then false else s.flag u }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .waiting ∧ (∀ j, j < s.n → j ≠ i → (s.num i ≠ 1 ∨ j < i) →
        s.flag j = false ∧ (s.num j = 0 ∨ s.num i < s.num j ∨ (s.num i = s.num j ∧ i < j))) then
      { s with
        pc := fun u => if u = i then .critical else s.pc u }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with
        pc := fun u => if u = i then .leaving else s.pc u }
    else s
  | .smudge i k =>
    if i < s.n ∧ s.pc i = .leaving then
      { s with
        num := fun u => if u = i then k else s.num u }
    else s
  | .finish i =>
    if i < s.n ∧ s.pc i = .leaving then
      { s with
        pc := fun u => if u = i then .idle else s.pc u
        num := fun u => if u = i then 0 else s.num u }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Thread) (a : Action) : Prop :=
  a = .flip i ∨ a = .raise i ∨ (∃ m, a = .choose i m) ∨ (∃ k, a = .scribble i k) ∨ a = .number i ∨
    a = .wave i ∨ a = .lower i ∨ a = .enter i ∨ a = .leave i ∨ (∃ k, a = .smudge i k) ∨
    a = .finish i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .raising) (fun s => s.pc t = .critical)

end Boulanger
