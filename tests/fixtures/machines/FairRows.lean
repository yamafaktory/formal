import Formal.Temporal

namespace FairRows

abbrev Cell := Fin 3

structure State where
  on : Fin 2 → Cell → Bool
  turn : Cell

inductive Action where
  | light (i : Cell)
  | wait

def Action.samples : List Action := .wait :: (List.finRange 3).map .light

def init : State := ⟨fun _ _ => false, 0⟩

def step (s : State) : Action → State
  | .light i => { s with on := fun r j => if j = i then true else s.on r j }
  | .wait => s

def lit : Prop :=
  Temporal.leadsTo init step
    (fun run => Temporal.fair (Action.light 0) run ∧ Temporal.fair (Action.light 1) run ∧
      Temporal.fair (Action.light 2) run)
    (fun s => s.on 0 0 = false) (fun s => ∀ j, s.on 1 j = true)

def dim : Prop :=
  Temporal.eventually init step
    (fun run => Temporal.fair (Action.light 0) run ∧ Temporal.fair (Action.light 1) run)
    (fun s => ∀ j, s.on 1 j = true)

end FairRows
