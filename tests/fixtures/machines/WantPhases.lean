import Formal.Temporal

namespace WantPhases

abbrev Thread := Nat

inductive Phase where
  | idle
  | asked
  | checked
  | served
  deriving DecidableEq

structure State where
  n : Nat
  want : Thread → Bool
  pc : Thread → Phase
  failed : Thread → Bool

inductive Action where
  | start (n : Nat)
  | ask (i : Thread)
  | check (i : Thread)
  | serve (i : Thread)
  | leave (i : Thread)

def begun (n : Nat) : State := ⟨n, fun _ => false, fun _ => .idle, fun _ => false⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with pc := fun u => if u = i then .asked else s.pc u
               want := fun u => if u = i then true else s.want u }
    else s
  | .check i =>
    if i < s.n ∧ s.pc i = .asked then
      { s with pc := fun u => if u = i then .checked else s.pc u
               want := fun u => if u = i then false else s.want u }
    else s
  | .serve i =>
    if i < s.n ∧ s.pc i = .checked then
      { s with pc := fun u => if u = i then .served else s.pc u }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .served then
      { s with pc := fun u => if u = i then .idle else s.pc u }
    else s

def linked (s : State) : Prop := ∀ t, s.want t = true → s.pc t = .asked

def moves (i : Thread) (a : Action) : Prop :=
  a = .check i ∨ a = .serve i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.want t = true) (fun s => s.pc t = .served)

end WantPhases
