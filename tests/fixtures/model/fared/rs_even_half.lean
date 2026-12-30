namespace EvenHalf

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs even_half -/
def even_half (input : Int) : Option (Lang.Result Int Int) := do
  let n : Int := input
  let v'1 : (Lang.Result Int Int) ← if ((Int.tmod n 2) == 0) then
    pure (Lang.Result.ok (Int.tdiv n 2))
  else
    pure (Lang.Result.error n)
  return v'1

def even_half.valid (input : Int) : Bool := (u8 input).isSome

def even_half.inputs : List Int := [0, 1]

def even_half_never_stops : Prop := ∀ input : Int, even_half.valid input = true → (even_half input).isSome = true

end EvenHalf
