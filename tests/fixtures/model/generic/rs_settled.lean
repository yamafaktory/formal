namespace Settled

def Int.samples : List Int := [0, 1, -1, 2, 255, 7, 6, 8, 3, 4]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

inductive Status (T : Type) where
  | Done (x0 : T)
  | Part
  deriving DecidableEq, Repr, Inhabited

def Status.isDone {T : Type} : Status T → Bool
  | .Done _ => true
  | _ => false

def Status.getDone {T : Type} [Inhabited T] : Status T → T
  | .Done x0 => (x0)
  | _ => default

def Status.fits {T : Type} (fitsT : T → Bool) : Status T → Bool
  | .Done y0 => (fitsT y0)
  | .Part  => true

def parted_status (input : Int) : Option (Status Char) := do
  let n : Int := input
  let v'1 : (Status Char) ← if (decide (n > 3)) then
    pure (Status.Done 'z')
  else
    pure (Status.Part : (Status Char))
  return v'1

def Status_is_done'1 (input : Status Char) : Option Bool := do
  let self : Status Char := input
  let v'2 : Bool ← if ((Status.isDone self)) then
    pure true
  else
    pure false
  return v'2

def Status_unwrap'2 (input : Status Char) : Option Char := do
  let self : Status Char := input
  let v'6 : Char ← if ((Status.isDone self)) then
    let held : Char := (Status.getDone self)
    pure held
  else
    none
  return v'6

/-- code: code.rs settled -/
def settled (input : Int) : Option (Char × Bool) := do
  let n : Int := input
  let v'4 ← if (!((Status.Done n) == (Status.Done 7))) then
    let v'1 ← parted_status (n)
    let v'3 ← Status_is_done'1 (v'1)
    pure (!v'3)
  else
    pure true
  let same : Bool := v'4
  let v'5 ← parted_status (n)
  let v'7 ← Status_unwrap'2 (v'5)
  return (v'7, same)

def settled.valid (input : Int) : Bool := (u8 input).isSome

def settled.inputs : List Int := [0, 1]

def settled_never_stops : Prop := ∀ input : Int, settled.valid input = true → (settled input).isSome = true

end Settled
