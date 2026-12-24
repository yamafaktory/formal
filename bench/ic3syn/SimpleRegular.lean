namespace SimpleRegular

def size : Nat := 3
inductive Label where
  | a1 | a2 | b | done
  deriving DecidableEq
structure State where
  x : Nat → Nat → Bool
  y : Nat → Nat
  pc : Nat → Label
inductive Action where
  | a1 (i : Nat)
  | a2 (i : Nat)
  | b (i v : Nat)
def init : State := ⟨fun _ v => decide (v = 0), fun _ => 0, fun _ => .a1⟩
def step (s : State) : Action → State
  | .a1 i => if i < size ∧ s.pc i = .a1 then
      { s with x := fun j v => if j = i then decide (v = 0 ∨ v = 1) else s.x j v,
               pc := fun j => if j = i then .a2 else s.pc j } else s
  | .a2 i => if i < size ∧ s.pc i = .a2 then
      { s with x := fun j v => if j = i then decide (v = 1) else s.x j v,
               pc := fun j => if j = i then .b else s.pc j } else s
  | .b i v => if i < size ∧ s.pc i = .b ∧ s.x ((i + size - 1) % size) v = true then
      { s with y := fun j => if j = i then v else s.y j,
               pc := fun j => if j = i then .done else s.pc j } else s
def correct (s : State) : Prop := (∀ i < size, s.pc i = .done) → ∃ i < size, s.y i = 1

end SimpleRegular
