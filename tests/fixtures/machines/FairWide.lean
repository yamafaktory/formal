import Formal.Temporal

namespace FairWide

structure State where
  value : Fin 160
  deriving DecidableEq

inductive Action where
  | put (v : Fin 160)
  | reset
  deriving DecidableEq

def Action.samples : List Action := .reset :: (List.finRange 160).map .put

def init : State := ⟨1⟩

def step (_ : State) : Action → State
  | .put v => ⟨v⟩
  | .reset => ⟨0⟩

def resets : Prop :=
  Temporal.leadsTo init step (Temporal.fair .reset) (fun s => s.value = 1) (fun s => s.value = 0)

def resets_when_it_can : Prop :=
  Temporal.leadsTo init step (Temporal.weak init step (· = .reset)) (fun s => s.value = 1)
    (fun s => s.value = 0)

end FairWide
