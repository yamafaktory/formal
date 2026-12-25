import Formal.Temporal

namespace InternalMemory

abbrev Thread := Nat

inductive Phase where
  | ready
  | busy
  | done
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  memory : Nat → Nat
  write : Thread → Bool
  address : Thread → Nat
  value : Thread → Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Thread) (w : Bool) (a v : Nat)
  | perform (i : Thread)
  | respond (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .ready, fun _ => 0, fun _ => false, fun _ => 0, fun _ => 0⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i w a v =>
    if i < s.n ∧ s.pc i = .ready then
      { s with
        pc := fun u => if u = i then .busy else s.pc u
        write := fun u => if u = i then w else s.write u
        address := fun u => if u = i then a else s.address u
        value := fun u => if u = i then v else s.value u }
    else s
  | .perform i =>
    if i < s.n ∧ s.pc i = .busy then
      { s with
        pc := fun u => if u = i then .done else s.pc u
        memory := fun a =>
          if s.write i = true ∧ a = s.address i then s.value i else s.memory a
        value := fun u =>
          if u = i then (if s.write i = true then 0 else s.memory (s.address i)) else s.value u }
    else s
  | .respond i =>
    if i < s.n ∧ s.pc i = .done then
      { s with
        pc := fun u => if u = i then .ready else s.pc u }
    else s

def moves (i : Thread) (a : Action) : Prop :=
  a = .perform i ∨ a = .respond i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .busy) (fun s => s.pc t = .ready)

end InternalMemory
