import Formal.Temporal

namespace NamedNodes

inductive Node where
  | left
  | middle
  | right
  deriving DecidableEq

inductive Phase where
  | waiting
  | holding
  | finished
  deriving DecidableEq

structure State where
  lock : Bool
  phase : Node → Phase

inductive Action where
  | acquire (n : Node)
  | release (n : Node)
  deriving DecidableEq

def Action.samples : List Action :=
  [.acquire .left, .acquire .middle, .acquire .right,
    .release .left, .release .middle, .release .right]

def init : State := ⟨false, fun _ => .waiting⟩

def step (s : State) : Action → State
  | .acquire n =>
    if s.lock = false ∧ s.phase n = .waiting then
      ⟨true, fun m => if m = n then .holding else s.phase m⟩
    else s
  | .release n =>
    if s.phase n = .holding then
      ⟨false, fun m => if m = n then .finished else s.phase m⟩
    else s

def one_holds (s : State) : Prop :=
  ∀ a b : Node, s.phase a = .holding → s.phase b = .holding → a = b

def right_waits (s : State) : Prop := ∀ n : Node, s.phase n = .finished → n ≠ .right

def all_finish : Prop :=
  Temporal.eventually init step
    (fun run => Temporal.fair (Action.acquire .left) run ∧
      Temporal.fair (Action.acquire .middle) run ∧ Temporal.fair (Action.acquire .right) run ∧
      Temporal.fair (Action.release .left) run ∧ Temporal.fair (Action.release .middle) run ∧
      Temporal.fair (Action.release .right) run)
    (fun s => ∀ n : Node, s.phase n = .finished)

def two_finish : Prop :=
  Temporal.reachable init step (fun s => s.phase .left = .finished ∧ s.phase .right = .finished)

end NamedNodes
