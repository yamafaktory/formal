import Formal.Temporal

namespace FairPasses

inductive Phase where
  | start
  | middle
  | done
  deriving DecidableEq

inductive Action where
  | go
  | rest
  deriving DecidableEq

def init : Phase := .start

def step (s : Phase) : Action → Phase
  | .go => match s with
    | .start => .middle
    | _ => .done
  | .rest => s

def comes : Prop :=
  Temporal.eventually init step (Temporal.weak init step (· = .go)) (fun s => s = .middle)

end FairPasses
