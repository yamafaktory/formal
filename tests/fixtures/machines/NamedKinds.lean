import Formal.Temporal

namespace NamedKinds

inductive Node : Type where
  | left
  | right
  deriving DecidableEq

inductive Phase where
  | waitingForTheLock
  | holdingTheLock
  deriving DecidableEq

structure Local where
  currentPhase : Phase
  previousPhase : Phase
  sentMessages : Nat
  receivedMessages : Nat

inductive Action where
  | left
  | right
  deriving DecidableEq

structure State where
  node : Node → Local
  tried : Action → Bool
  seen : Bool → Bool

def init : State :=
  ⟨fun _ => ⟨.waitingForTheLock, .waitingForTheLock, 0, 0⟩, fun _ => false, fun _ => false⟩

def node : Action → Node
  | .left => .left
  | .right => .right

def step (s : State) (a : Action) : State where
  node := fun n => if n = node a then { s.node n with currentPhase := .holdingTheLock } else s.node n
  tried := fun b => if b = a then true else s.tried b
  seen := fun b => if b = (a = .left) then true else s.seen b

def all_hold : Prop :=
  Temporal.eventually init step
    (fun run => Temporal.fair Action.left run ∧ Temporal.fair Action.right run)
    (fun s => ∀ n : Node, (s.node n).currentPhase = .holdingTheLock)

def left_tried : Prop :=
  Temporal.eventually init step (Temporal.fair Action.left) (fun s => s.tried .left = true)

def right_seen : Prop :=
  Temporal.eventually init step (Temporal.fair Action.left) (fun s => s.seen false = true)

end NamedKinds
