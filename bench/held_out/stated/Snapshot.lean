import Formal.Temporal

namespace Snapshot

abbrev Thread := Nat

inductive Phase where
  | start
  | read
  | update
  | commit
  | done
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  store : Nat → Nat
  active : Thread → Bool
  missed : Thread → Nat → Bool
  snapshot : Thread → Nat → Nat
  reads : Thread → List Nat
  writes : Thread → List Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Thread) (r w : List Nat)
  | look (i : Thread)
  | change (i : Thread)
  | commit (i : Thread)
  | abort (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .start, fun _ => 0, fun _ => false, fun _ _ => false, fun _ _ => 0,
    fun _ => [], fun _ => []⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i r w =>
    if i < s.n ∧ s.pc i = .start ∧ r ≠ [] ∧ w ≠ [] then
      { s with
        pc := fun u => if u = i then .read else s.pc u
        active := fun u => if u = i then true else s.active u
        snapshot := fun u => if u = i then s.store else s.snapshot u
        reads := fun u => if u = i then r else s.reads u
        writes := fun u => if u = i then w else s.writes u }
    else s
  | .look i =>
    if i < s.n ∧ s.pc i = .read then
      { s with
        pc := fun u => if u = i then .update else s.pc u }
    else s
  | .change i =>
    if i < s.n ∧ s.pc i = .update then
      { s with
        pc := fun u => if u = i then .commit else s.pc u
        snapshot := fun u k => if u = i ∧ k ∈ s.writes i then i + 1 else s.snapshot u k }
    else s
  | .commit i =>
    if i < s.n ∧ s.pc i = .commit ∧ (∀ k, k ∈ s.writes i → s.missed i k = false) then
      { s with
        pc := fun u => if u = i then .done else s.pc u
        active := fun u => if u = i then false else s.active u
        missed := fun u k =>
          if u ≠ i ∧ s.active u = true ∧ k ∈ s.writes i then true else s.missed u k
        store := fun k => if k ∈ s.writes i then s.snapshot i k else s.store k }
    else s
  | .abort i =>
    if i < s.n ∧ s.pc i = .commit ∧ (∃ k, k ∈ s.writes i ∧ s.missed i k = true) then
      { s with
        pc := fun u => if u = i then .done else s.pc u }
    else s

def moves (i : Thread) (a : Action) : Prop :=
  (∃ r w, a = .ask i r w) ∨ a = .look i ∨ a = .change i ∨ a = .commit i ∨ a = .abort i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .start) (fun s => s.pc t = .done)

def left : Phase → Nat
  | .start => 4
  | .read => 3
  | .update => 2
  | .commit => 1
  | .done => 0

def served.measure (_ : Thread) (s : State) : Nat :=
  Temporal.total (fun u => left (s.pc u)) s.n

end Snapshot
