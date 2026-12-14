namespace Queue

inductive Kind where
  | small
  | large
  deriving DecidableEq, Repr, Hashable

inductive Action where
  | add
  | drop
  deriving DecidableEq, Repr, Hashable

structure State where
  items : List Kind
  deriving DecidableEq, Repr, Hashable

def init : State := ⟨[]⟩

def step (s : State) : Action → State
  | .add => if s.items.length < 3 then ⟨.small :: s.items⟩ else s
  | .drop => ⟨s.items.drop 1⟩

def first_two_differ (s : State) : Prop :=
  match s.items with
  | a :: b :: _ => a ≠ b
  | _ => True

end Queue
