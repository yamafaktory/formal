namespace Best

def Int.samples : List Int := [0, 1, -1, 2, 255, -32768, 32767, 7, 6, 8]

def i16 (n : Int) : Option Int := if (-32768) ≤ n ∧ n ≤ 32767 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Rank where
  level : Int
  order : Int
  deriving DecidableEq, Repr, Inhabited

def Rank.fits (p : Rank) : Bool := (u8 p.level).isSome && (i16 p.order).isSome

def larger'1 (input : Rank × Rank) : Option Rank := do
  let a : Rank := input.1
  let b : Rank := input.2
  let v'1 : Rank ← if ((decide (b.level < a.level)) || (b.level == a.level && (decide (b.order < a.order)))) then
    pure a
  else
    pure b
  return v'1

def larger'2 (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'3 : Int ← if (decide (a > b)) then
    pure a
  else
    pure b
  return v'3

def larger'3 (input : Char × Char) : Option Char := do
  let a : Char := input.1
  let b : Char := input.2
  let v'5 : Char ← if (decide (a > b)) then
    pure a
  else
    pure b
  return v'5

/-- code: code.rs best -/
def best (input : Rank × Int × Char) : Option (Rank × Int × Char) := do
  let a : Rank := input.1
  let level : Int := input.2.1
  let letter : Char := input.2.2
  let other : Rank := ({ level := level, order := 0 } : Rank)
  let v'2 ← larger'1 (a, other)
  let v'4 ← larger'2 (a.level, 7)
  let v'6 ← larger'3 (letter, 'm')
  return (v'2, v'4, v'6)

def best.valid (input : Rank × Int × Char) : Bool := (Rank.fits input.1) && (u8 input.2.1).isSome

def best.inputs : List (Rank × Int × Char) := [((Rank.mk (0) (0)), 0, 'a'), ((Rank.mk (1) (1)), 1, '1')]

def best_never_stops : Prop := ∀ input : Rank × Int × Char, best.valid input = true → (best input).isSome = true

end Best
