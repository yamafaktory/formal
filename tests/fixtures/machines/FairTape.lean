import Formal.Temporal

namespace FairTape

structure Tape where
  size : Nat
  head : Fin (size + 1)

structure Marks extends Tape where
  marks : Fin 2 → Bool

inductive Action where
  | move
  | mark (i : Fin 2)
  | wait

def Action.samples : List Action := [.move, .mark 0, .mark 1, .wait]

def init : Marks := ⟨⟨2, 0⟩, fun _ => false⟩

def step (s : Marks) : Action → Marks
  | .move => { s with head := if s.head.val < s.size then s.head + 1 else s.head }
  | .mark i => { s with marks := fun j => if j = i then true else s.marks j }
  | .wait => s

def arrives : Prop :=
  Temporal.eventually init step (Temporal.fair Action.move) (fun s => s.head.val = s.size)

end FairTape
