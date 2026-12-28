namespace Halved

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3]

def Lang.decimal (n : Int) : List Char := (toString n).toList

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

/-- code: code.rs halved -/
def halved (input : Int) : Option (Lang.Result Int (List Char)) := do
  let n : Int := input
  if ((Int.tmod n 2) == 1) then
    return (Lang.Result.error ((Lang.decimal n) ++ (" is odd".toList)))
  return (Lang.Result.ok (Int.tdiv n 2))

def halved.valid (input : Int) : Bool := (u32 input).isSome

def halved.inputs : List Int := [0, 1]

def halved_never_stops : Prop := ∀ input : Int, halved.valid input = true → (halved input).isSome = true

end Halved
