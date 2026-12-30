namespace TallTwice

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure Tree where
  height : Int
  deriving DecidableEq, Repr, Inhabited

def Tree.fits (p : Tree) : Bool := (usize p.height).isSome

def str_tall (input : List Char) : Option Int := do
  let self : List Char := input
  return (Int.ofNat (Lang.size self))

/-- code: code.rs Tall.twice, with Self = str -/
def Tall_twice (input : List Char) : Option Int := do
  let self : List Char := input
  let v'1 ← str_tall (self)
  let v'2 ← (usize (v'1 * 2))
  return v'2

def Tall_twice.inputs : List (List Char) := [[], ['a', '1']]

def Tall_twice_never_stops : Prop := ∀ input : List Char, (Tall_twice input).isSome = true

end TallTwice
