namespace SingleLaneBridge

structure State where
  cars : Nat
  right : Nat → Bool
  location : Nat → Nat
  waiting : List Nat

inductive Action where
  | turn (car : Nat)
  | start (cars : Nat)
  | outside (car : Nat)
  | inside (car : Nat)
  | enter

def init : State := ⟨0, fun _ => false, fun _ => 1, []⟩

def onBridge (l : Nat) : Prop := l = 4 ∨ l = 5

instance (l : Nat) : Decidable (onBridge l) := by
  unfold onBridge
  infer_instance

def next (s : State) (c : Nat) : Nat :=
  if s.right c = true then (if 1 < s.location c then s.location c - 1 else 8)
  else (if s.location c < 8 then s.location c + 1 else 1)

def moved (s : State) (c : Nat) : Nat → Nat := fun d => if d = c then next s c else s.location d

def queued (s : State) (c : Nat) : List Nat :=
  if (s.right c = true ∧ next s c = 6) ∨ (s.right c = false ∧ next s c = 3) then s.waiting ++ [c]
  else s.waiting

def step (s : State) : Action → State
  | .turn c =>
    if s.cars = 0 ∧ s.right c = false then
      { s with
        right := fun d => if d = c then true else s.right d
        location := fun d => if d = c then 8 else s.location d }
    else s
  | .start n => if s.cars = 0 then { s with cars := n } else s
  | .outside c =>
    if c < s.cars ∧ ¬onBridge (next s c) then
      { s with location := moved s c, waiting := queued s c }
    else s
  | .inside c =>
    if c < s.cars ∧ onBridge (s.location c) ∧ ∀ d, d < s.cars → s.location d ≠ next s c then
      { s with location := moved s c, waiting := queued s c }
    else s
  | .enter =>
    match s.waiting with
    | [] => s
    | c :: rest =>
      if (∀ d, d < s.cars → ¬onBridge (s.location d)) ∨
          (¬onBridge (s.location c) ∧
            (∀ d, d < s.cars → onBridge (s.location d) → s.right d = s.right c) ∧
            ∀ d, d < s.cars → s.location d ≠ next s c) then
        { s with location := moved s c, waiting := rest }
      else s

def one_car_in_each_place (s : State) : Prop :=
  ∀ a b, a < s.cars → b < s.cars → onBridge (s.location a) → s.location a = s.location b → a = b

def one_direction (s : State) : Prop :=
  ∀ r l, r < s.cars → l < s.cars → s.right r = true → s.right l = false →
    ¬(onBridge (s.location r) ∧ onBridge (s.location l))

end SingleLaneBridge
