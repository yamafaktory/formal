namespace Reached

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615, 3, 4, 5, 9, 8, 10]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def sum (input : Unit) : Option Int := do
  let v'3 ← (usize (3 + 4))
  return v'3

/-- code: code.rs reached -/
def reached (input : Int) : Option (Lang.Result Int Int) := do
  let n : Int := input
  let held : (Option Int) := (some n)
  let v'1 ← if (Option.isSome held) then
    let n'2 : Int := (Option.getD held default)
    let v'6 : Int := n'2
    let v'4 ← sum ()
    let v'5 ← (usize (v'4 + 4))
    pure (decide (v'6 < v'5))
  else
    pure false
  let v'11 : (Lang.Result Int Int) ← if v'1 then
    let n'7 : Int := (Option.getD held default)
    let v'9 : Int := n'7
    let v'8 ← (usize (3 + 4))
    let v'10 ← (usize (v'9 + v'8))
    pure (Lang.Result.ok v'10)
  else
    pure (Lang.Result.error 9)
  return v'11

def reached.valid (input : Int) : Bool := (usize input).isSome

def reached.inputs : List Int := [0, 1]

def reached_never_stops : Prop := ∀ input : Int, reached.valid input = true → (reached input).isSome = true

end Reached
