namespace Lowest

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 255, 3]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Spot where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

def Spot.fits (p : Spot) : Bool := (i32 p.x).isSome && (i32 p.y).isSome

/-- code: code.rs lowest -/
def lowest (input : Spot × Int × (List Int)) : Option Int := do
  let first' : Spot := input.1
  let second' : Int := input.2.1
  let third' : List Int := input.2.2
  let x : Int := first'.x
  let other : Int := first'.y
  let a : Int := (third'[0]!)
  let b : Int := (third'[1]!)
  return (min (min (min x other) (Int.tdiv a 2)) b)

def lowest.valid (input : Spot × Int × (List Int)) : Bool := (Spot.fits input.1) && (u8 input.2.1).isSome && input.2.2.length == 2 && input.2.2.all (fun x0 => (i32 x0).isSome)

def lowest.inputs : List (Spot × Int × (List Int)) := [((Spot.mk (0) (0)), 0, [0, 0]), ((Spot.mk (1) (1)), 1, [1, 2]), ((Spot.mk (2) (2)), 2, [2, 4]), ((Spot.mk (3) (3)), 3, [3, 6]), ((Spot.mk (4) (4)), 4, [4, 8])]

def lowest_never_stops : Prop := ∀ input : Spot × Int × (List Int), lowest.valid input = true → (lowest input).isSome = true

end Lowest
