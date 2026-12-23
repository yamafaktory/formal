namespace SoleRefinement

inductive Light where
  | red
  | amber
  | green
  deriving DecidableEq

structure State where
  at_ : Nat → Light

inductive Action where
  | tick (r : Nat)

def init : State := ⟨fun _ => .red⟩

def after : Light → Light
  | .red => .green
  | .green => .amber
  | .amber => .red

def step (s : State) : Action → State
  | .tick r => { s with at_ := fun x => if x = r then after (s.at_ x) else s.at_ x }

def set (f : Nat → Light) (r : Nat) (value : Light) : Nat → Light :=
  fun x => if x = r then value else f x

def next (old new : Nat → Light) : Prop :=
  ∃ r, (old r = .red ∧ new = set old r .green) ∨ (old r = .green ∧ new = set old r .amber) ∨
    (old r = .amber ∧ new = set old r .red)

def moves (s : State) (a : Action) : Prop :=
  (step s a).at_ = s.at_ ∨ next s.at_ (step s a).at_

def refines (s : State) : Prop := ∀ a, moves s a

end SoleRefinement
