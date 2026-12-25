import Formal.Temporal

namespace Dijkstra

abbrev Thread := Nat

inductive Phase where
  | idle
  | testing
  | opening
  | looking
  | claiming
  | closing
  | scanning
  | critical
  | leaving
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Phase
  b : Thread → Bool
  c : Thread → Bool
  k : Nat

inductive Action where
  | start (n : Nat)
  | ask (i : Thread)
  | mine (i : Thread)
  | other (i : Thread)
  | opens (i : Thread)
  | free (i : Thread)
  | taken (i : Thread)
  | claim (i : Thread)
  | closes (i : Thread)
  | retry (i : Thread)
  | enter (i : Thread)
  | leave (i : Thread)
  | finish (i : Thread)

def begun (n : Nat) : State :=
  ⟨n, fun _ => .idle, fun _ => true, fun _ => true, 0⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .ask i =>
    if i < s.n ∧ s.pc i = .idle then
      { s with
        pc := fun u => if u = i then .testing else s.pc u
        b := fun u => if u = i then false else s.b u }
    else s
  | .mine i =>
    if i < s.n ∧ s.pc i = .testing ∧ s.k = i then
      { s with
        pc := fun u => if u = i then .closing else s.pc u }
    else s
  | .other i =>
    if i < s.n ∧ s.pc i = .testing ∧ s.k ≠ i then
      { s with
        pc := fun u => if u = i then .opening else s.pc u }
    else s
  | .opens i =>
    if i < s.n ∧ s.pc i = .opening then
      { s with
        pc := fun u => if u = i then .looking else s.pc u
        c := fun u => if u = i then true else s.c u }
    else s
  | .free i =>
    if i < s.n ∧ s.pc i = .looking ∧ s.b s.k = true then
      { s with
        pc := fun u => if u = i then .claiming else s.pc u }
    else s
  | .taken i =>
    if i < s.n ∧ s.pc i = .looking ∧ s.b s.k = false then
      { s with
        pc := fun u => if u = i then .testing else s.pc u }
    else s
  | .claim i =>
    if i < s.n ∧ s.pc i = .claiming then
      { s with
        pc := fun u => if u = i then .testing else s.pc u
        k := i }
    else s
  | .closes i =>
    if i < s.n ∧ s.pc i = .closing then
      { s with
        pc := fun u => if u = i then .scanning else s.pc u
        c := fun u => if u = i then false else s.c u }
    else s
  | .retry i =>
    if i < s.n ∧ s.pc i = .scanning ∧ (∃ j, j < s.n ∧ j ≠ i ∧ s.c j = false) then
      { s with
        pc := fun u => if u = i then .testing else s.pc u }
    else s
  | .enter i =>
    if i < s.n ∧ s.pc i = .scanning ∧ (∀ j, j < s.n → j ≠ i → s.c j = true) then
      { s with
        pc := fun u => if u = i then .critical else s.pc u }
    else s
  | .leave i =>
    if i < s.n ∧ s.pc i = .critical then
      { s with
        pc := fun u => if u = i then .leaving else s.pc u
        c := fun u => if u = i then true else s.c u }
    else s
  | .finish i =>
    if i < s.n ∧ s.pc i = .leaving then
      { s with
        pc := fun u => if u = i then .idle else s.pc u
        b := fun u => if u = i then true else s.b u }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

def moves (i : Thread) (a : Action) : Prop :=
  a = .mine i ∨ a = .other i ∨ a = .opens i ∨ a = .free i ∨ a = .taken i ∨ a = .claim i ∨
    a = .closes i ∨ a = .retry i ∨ a = .enter i ∨ a = .leave i ∨ a = .finish i

def served : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .testing) (fun s => s.pc t = .critical)

end Dijkstra
