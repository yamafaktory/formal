namespace LearnedCondition

structure State where
  count : Nat
  lock : Nat → Bool
  crit : Nat → Bool
  free : Bool

inductive Action where
  | take (i : Nat)
  | enter (i : Nat)
  | leave (i : Nat)

def init : State := ⟨0, fun _ => false, fun _ => false, true⟩

open Classical in
noncomputable def step (s : State) : Action → State
  | .take i => if s.free = true then { s with count := s.count + 2, free := false, lock := fun x => if x = i then true else s.lock x } else s
  | .enter i => if s.lock i = true then { s with count := if s.free = true then s.count + 1 else s.count + 2, crit := fun x => if x = i then true else s.crit x } else s
  | .leave i => if s.crit i = true then { s with count := s.count + 2, free := true, lock := fun x => if x = i then false else s.lock x, crit := fun x => if x = i then false else s.crit x } else s

def even (s : State) : Prop := s.count % 2 = 0 ∧ ∀ i, s.lock i = true → (step s (.enter i)).count % 2 = 0

end LearnedCondition
