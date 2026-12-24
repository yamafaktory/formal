namespace Barriers

inductive Location where
  | a0
  | a1
  | a2
  | a3
  | a4
  | a5
  | a6
  | a7
  | a8
  | a9
  | a10
  | a11
  | a12
  deriving DecidableEq

structure State where
  n : Nat
  lock : Bool
  gate1 : Nat
  gate2 : Nat
  rdv : Nat
  pc : Nat → Location

inductive Action where
  | start (n : Nat)
  | move (p : Nat)

def init : State := ⟨0, true, 0, 0, 0, fun _ => .a0⟩

def goto (s : State) (p : Nat) (l : Location) : Nat → Location :=
  fun q => if q = p then l else s.pc q

def step (s : State) : Action → State
  | .start n => if s.n = 0 then { s with n := n } else s
  | .move p =>
    if p < s.n then
      match s.pc p with
      | .a0 => { s with pc := goto s p .a1 }
      | .a1 => if s.lock = true then { s with lock := false, pc := goto s p .a2 } else s
      | .a2 => { s with rdv := s.rdv + 1, pc := goto s p .a3 }
      | .a3 => if s.rdv = s.n then { s with pc := goto s p .a4 } else { s with pc := goto s p .a5 }
      | .a4 => { s with gate1 := s.gate1 + s.n, pc := goto s p .a5 }
      | .a5 => { s with lock := true, pc := goto s p .a6 }
      | .a6 => if 0 < s.gate1 then { s with gate1 := s.gate1 - 1, pc := goto s p .a7 } else s
      | .a7 => if s.lock = true then { s with lock := false, pc := goto s p .a8 } else s
      | .a8 => { s with rdv := s.rdv - 1, pc := goto s p .a9 }
      | .a9 => if s.rdv = 0 then { s with pc := goto s p .a10 } else { s with pc := goto s p .a11 }
      | .a10 => { s with gate2 := s.gate2 + s.n, pc := goto s p .a11 }
      | .a11 => { s with lock := true, pc := goto s p .a12 }
      | .a12 => if 0 < s.gate2 then { s with gate2 := s.gate2 - 1, pc := goto s p .a0 } else s
    else s

def locked (s : State) (p : Nat) : Prop :=
  s.pc p = .a2 ∨ s.pc p = .a3 ∨ s.pc p = .a4 ∨ s.pc p = .a5 ∨ s.pc p = .a8 ∨ s.pc p = .a9 ∨
    s.pc p = .a10 ∨ s.pc p = .a11

def one_holds_the_lock (s : State) : Prop := ∀ i j, i ≠ j → ¬(locked s i ∧ locked s j)

def the_lock_is_taken (s : State) : Prop := ∀ p, locked s p → s.lock = false

def first (s : State) (p : Nat) : Prop :=
  s.pc p = .a0 ∨ s.pc p = .a1 ∨ s.pc p = .a2 ∨ s.pc p = .a3 ∨ s.pc p = .a4

def second (s : State) (p : Nat) : Prop :=
  s.pc p = .a7 ∨ s.pc p = .a8 ∨ s.pc p = .a9 ∨ s.pc p = .a10

def one_chamber_is_empty (s : State) : Prop :=
  ∀ p q, p < s.n → q < s.n → ¬(first s p ∧ second s q)

end Barriers
