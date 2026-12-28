namespace PartedStatus

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

inductive Status (T : Type) where
  | Done (x0 : T)
  | Part
  deriving DecidableEq, Repr, Inhabited

def Status.fits {T : Type} (fitsT : T → Bool) : Status T → Bool
  | .Done y0 => (fitsT y0)
  | .Part  => true

/-- code: code.rs parted_status -/
def parted_status (input : Int) : Option (Status Char) := do
  let n : Int := input
  let v'1 : (Status Char) ← if (decide (n > 3)) then
    pure (Status.Done 'z')
  else
    pure (Status.Part : (Status Char))
  return v'1

def parted_status.valid (input : Int) : Bool := (u8 input).isSome

def parted_status.inputs : List Int := [0, 1]

def parted_status_never_stops : Prop := ∀ input : Int, parted_status.valid input = true → (parted_status input).isSome = true

end PartedStatus
