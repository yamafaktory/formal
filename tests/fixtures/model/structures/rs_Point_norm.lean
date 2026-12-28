namespace PointNorm

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, -2147483648, 2147483647]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

structure Point where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

def Point.fits (p : Point) : Bool := (i64 p.x).isSome && (i32 p.y).isSome

/-- code: code.rs Point.norm -/
def Point_norm (input : Point × Int) : Option Int := do
  let self : Point := input.1
  let k : Int := input.2
  return (i64.wrap (self.x + k))

def Point_norm.valid (input : Point × Int) : Bool := (Point.fits input.1) && (i64 input.2).isSome

def Point_norm.inputs : List (Point × Int) := [((Point.mk (0) (0)), 0), ((Point.mk (1) (1)), 1)]

def Point_norm_never_stops : Prop := ∀ input : Point × Int, Point_norm.valid input = true → (Point_norm input).isSome = true

end PointNorm
