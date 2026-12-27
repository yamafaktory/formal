import Formal.Temporal

namespace TicketMeasure

abbrev Thread := Nat

inductive Location where
  | idle
  | waiting
  | critical
  deriving DecidableEq

structure State where
  n : Nat
  pc : Thread → Location
  service : Nat
  nextTicket : Nat
  m : Thread → Nat

inductive Action where
  | start (n : Nat)
  | take (t : Thread)
  | enter (t : Thread)
  | leave (t : Thread)

def begun (n : Nat) : State := ⟨n, fun _ => .idle, 0, 0, fun _ => 0⟩

def init : State := begun 0

def step (s : State) : Action → State
  | .start n => if s.n = 0 then begun n else s
  | .take t =>
    if t < s.n ∧ s.pc t = .idle then
      { s with
        pc := fun u => if u = t then .waiting else s.pc u
        nextTicket := s.nextTicket + 1
        m := fun u => if u = t then s.nextTicket else s.m u }
    else s
  | .enter t =>
    if t < s.n ∧ s.pc t = .waiting ∧ s.m t ≤ s.service then
      { s with pc := fun u => if u = t then .critical else s.pc u }
    else s
  | .leave t =>
    if t < s.n ∧ s.pc t = .critical then
      { s with pc := fun u => if u = t then .idle else s.pc u, service := s.service + 1 }
    else s

def mutual_exclusion (s : State) : Prop :=
  ∀ t u, s.pc t = .critical → s.pc u = .critical → t = u

def moves (t : Thread) (a : Action) : Prop := a = .take t ∨ a = .enter t ∨ a = .leave t

def non_starvation : Prop :=
  ∀ n t, t < n →
    Temporal.leadsTo (begun n) step
      (fun run => ∀ u, u < n → Temporal.weak (begun n) step (moves u) run)
      (fun s => s.pc t = .waiting) (fun s => s.pc t = .critical)

def non_starvation.measure (t : Thread) (s : State) : Nat × Nat :=
  (s.m t - s.service, if ∃ u, u < s.n ∧ s.pc u = .critical then 0 else 1)

def non_starvation.helper (_ : Thread) (s : State) (u : Thread) : Prop :=
  s.m u = s.service ∧ s.pc u ≠ .idle

instance : Decidable (non_starvation.helper t s u) := by
  unfold non_starvation.helper; infer_instance

def queue_is_full (s : State) : Prop :=
  ∀ k, s.service ≤ k → k < s.nextTicket → ∃ u, u < s.n ∧ s.pc u ≠ .idle ∧ s.m u = k

end TicketMeasure
