namespace Simple

def size : Nat := 3
inductive Label where
  | a | b | done
  deriving DecidableEq
structure State where
  x : Nat → Nat
  y : Nat → Nat
  pc : Nat → Label
inductive Action where
  | a (i : Nat)
  | b (i : Nat)
def init : State := ⟨fun _ => 0, fun _ => 0, fun _ => .a⟩
def step (s : State) : Action → State
  | .a i => if i < size ∧ s.pc i = .a then
      { s with x := fun j => if j = i then 1 else s.x j,
               pc := fun j => if j = i then .b else s.pc j } else s
  | .b i => if i < size ∧ s.pc i = .b then
      { s with y := fun j => if j = i then s.x ((i + size - 1) % size) else s.y j,
               pc := fun j => if j = i then .done else s.pc j } else s
def correct (s : State) : Prop := (∀ i < size, s.pc i = .done) → ∃ i < size, s.y i = 1

end Simple
