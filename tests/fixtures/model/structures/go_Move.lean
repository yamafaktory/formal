namespace Move

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, -128, 127, 3, 4, 5, 300, 299, 301]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def i8.wrap (n : Int) : Int := (n - (-128)) % 2 ^ 8 + (-128)

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

structure Point where
  X : Int
  Y : Int
  Ok : Bool
  deriving DecidableEq, Repr, Inhabited

def Point.fits (p : Point) : Bool := (isize p.X).isSome && (isize p.Y).isSome

structure Outer where
  P : Point
  N : Int
  deriving DecidableEq, Repr, Inhabited

def Outer.fits (p : Outer) : Bool := (Point.fits p.P) && (i8 p.N).isSome

def Point_Norm (input : Point × Int) : Option Int := do
  let p : Point := input.1
  let k : Int := input.2
  return (isize.wrap (p.X + k))

/-- code: code.go Move -/
def Move (input : Point × Int) : Option Outer := do
  let p : Point := input.1
  let k : Int := input.2
  let mut q : Point := ({ X := 1, Y := p.Y, Ok := false } : Point)
  let r : Point := ({ X := 1, Y := 2, Ok := true } : Point)
  let z : Point := (Point.mk 0 0 false)
  q := { q with X := 3 }
  q := { q with Y := (isize.wrap (q.Y + r.X)) }
  let mut o : Outer := ({ P := p, N := 0 } : Outer)
  let mut c : Outer := o
  c := { c with P.X := (isize.wrap (c.P.X + 1)) }
  c := { c with N := (i8.wrap (c.N - (i8.wrap k))) }
  if (k == 4) then
    let v'2 : Point := z
    let v'1 ← (Lang.nonzero p.X)
    return ({ P := v'2, N := (i8.wrap (i8.wrap (isize.wrap (Int.tdiv 300 v'1)))) } : Outer)
  if ((p == r) || q.Ok) then
    let v'3 ← Point_Norm (p, 3)
    return ({ P := ({ X := v'3, Y := 0, Ok := false } : Point), N := 0 } : Outer)
  o := { o with N := c.N }
  o := { o with P.Y := (isize.wrap (c.P.X + q.Y)) }
  return o

def Move.valid (input : Point × Int) : Bool := (Point.fits input.1) && (i8 input.2).isSome

def Move.inputs : List (Point × Int) := [((Point.mk (0) (0) (false)), 0), ((Point.mk (1) (1) (true)), 1)]

def Move_never_stops : Prop := ∀ input : Point × Int, Move.valid input = true → (Move input).isSome = true

end Move
