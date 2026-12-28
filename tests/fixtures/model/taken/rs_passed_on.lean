namespace PassedOn

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 3, 4, 5, 9, 8, 10, 6, 7]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

structure Spot where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

def Spot.fits (p : Spot) : Bool := (i32 p.x).isSome && (i32 p.y).isSome

def second_word (input : Int × (List Char)) : Option (List Char) := do
  let first' : Int × (List Char) := input
  let word : (List Char) := first'.2
  return word

def lowest (input : Spot × Int × (List Int)) : Option Int := do
  let first' : Spot := input.1
  let second' : Int := input.2.1
  let third' : List Int := input.2.2
  let x : Int := first'.x
  let other : Int := first'.y
  let a : Int := (third'[0]!)
  let b : Int := (third'[1]!)
  return (min (min (min x other) (Int.tdiv a 2)) b)

def first_of (input : (Int × (Int × Bool)) × Int) : Option Int := do
  let first' : Int × (Int × Bool) := input.1
  let n : Int := input.2
  let a : Int := first'.1
  let b : Int := first'.2.1
  let a'4 : Int := (Int.tdiv a 2)
  let v'5 : Int ← if (decide (n > a'4)) then
    pure b
  else
    pure a'4
  return v'5

/-- code: code.rs passed_on -/
def passed_on (input : (List Char) × Int) : Option (Int × Int × Int) := do
  let text : List Char := input.1
  let x : Int := input.2
  let v'1 ← second_word ((3, text))
  let v'3 : Int := (Int.ofNat (Lang.size v'1))
  let v'2 ← lowest (({ x := x, y := 4 } : Spot), 0, [x, 9])
  let v'6 ← first_of ((6, (7, true)), 3)
  return (v'3, v'2, v'6)

def passed_on.valid (input : (List Char) × Int) : Bool := (i32 input.2).isSome

def passed_on.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1)]

def passed_on_never_stops : Prop := ∀ input : (List Char) × Int, passed_on.valid input = true → (passed_on input).isSome = true

end PassedOn
