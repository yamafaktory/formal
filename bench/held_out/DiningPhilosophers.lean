namespace DiningPhilosophers

structure State where
  n : Nat
  left : Nat → Bool
  right : Nat → Bool
  free : Nat → Bool

inductive Action where
  | start (n : Nat)
  | takeLeft (p : Nat)
  | takeRight (p : Nat)
  | release (p : Nat)

def init : State := ⟨0, fun _ => false, fun _ => false, fun _ => true⟩

def next (s : State) (p : Nat) : Nat := if p + 1 = s.n then 0 else p + 1

def canTakeLeft (s : State) (p : Nat) : Prop :=
  p < s.n ∧ (p % 2 = 1 → s.left p = false ∧ s.right p = true) ∧ s.free p = true

def canTakeRight (s : State) (p : Nat) : Prop :=
  p < s.n ∧ (p % 2 = 0 → s.left p = true ∧ s.right p = false) ∧ s.free (next s p) = true

def canRelease (s : State) (p : Nat) : Prop := p < s.n ∧ s.left p = true ∧ s.right p = true

instance (s : State) (p : Nat) : Decidable (canTakeLeft s p) := by
  unfold canTakeLeft
  infer_instance

instance (s : State) (p : Nat) : Decidable (canTakeRight s p) := by
  unfold canTakeRight
  infer_instance

instance (s : State) (p : Nat) : Decidable (canRelease s p) := by
  unfold canRelease
  infer_instance

def step (s : State) : Action → State
  | .start n => if s.n = 0 ∧ 1 < n then { s with n := n } else s
  | .takeLeft p =>
    if canTakeLeft s p then
      { s with
        left := fun q => if q = p then true else s.left q
        free := fun f => if f = p then false else s.free f }
    else s
  | .takeRight p =>
    if canTakeRight s p then
      { s with
        right := fun q => if q = p then true else s.right q
        free := fun f => if f = next s p then false else s.free f }
    else s
  | .release p =>
    if canRelease s p then
      { s with
        left := fun q => if q = p then false else s.left q
        right := fun q => if q = p then false else s.right q
        free := fun f => if f = p ∨ f = next s p then true else s.free f }
    else s

def no_deadlock (s : State) : Prop :=
  0 < s.n → ∃ p, p < s.n ∧ (canTakeLeft s p ∨ canTakeRight s p ∨ canRelease s p)

end DiningPhilosophers
