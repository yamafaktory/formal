namespace Turn

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, -2147483648, 2147483647, 4, 3, 5, 7, 6, 8, 9, 10]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

structure Point where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

def Point.fits (p : Point) : Bool := (i64 p.x).isSome && (i32 p.y).isSome

inductive Shape where
  | Round
  | Box (w : Int) (h : Int)
  | Line (x0 : Int) (x1 : Point)
  | One (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def Shape.isRound : Shape → Bool
  | .Round => true
  | _ => false

def Shape.isBox : Shape → Bool
  | .Box _ _ => true
  | _ => false

def Shape.getBox : Shape → Int × Int
  | .Box x0 x1 => (x0, x1)
  | _ => default

def Shape.isOne : Shape → Bool
  | .One _ => true
  | _ => false

def Shape.getOne : Shape → Int
  | .One x0 => (x0)
  | _ => default

def Shape.fits : Shape → Bool
  | .Round  => true
  | .Box y0 y1 => (i64 y0).isSome && (i64 y1).isSome
  | .Line y0 y1 => (i64 y0).isSome && (Point.fits y1)
  | .One y0 => (i32 y0).isSome

def Point_new (input : Int) : Option Point := do
  let x : Int := input
  return ({ x := x, y := 7 } : Point)

def Point_mix (input : Point × Point) : Option Point := do
  let self : Point := input.1
  let other : Point := input.2
  return { other with y := 1 }

/-- code: code.rs turn -/
def turn (input : Shape × Int) : Option Shape := do
  let s : Shape := input.1
  let k : Int := input.2
  let v'1 ← Point_new (4)
  let p : Point := v'1
  let v'6 : Shape ← if ((Shape.isRound s)) then
    pure (Shape.One k)
  else
    let v'5 : Shape ← if ((Shape.isOne s) && ((Shape.getOne s) == 1)) then
      let v'2 ← Point_mix (p, ({ x := 2, y := k } : Point))
      pure (Shape.Line 9 v'2)
    else
      let v'4 : Shape ← if ((Shape.isBox s)) then
        let w : Int := (Shape.getBox s).1
        let h : Int := (Shape.getBox s).2
        pure (Shape.Box h w)
      else
        let other : Shape := s
        let v'3 : Shape ← if (other == (Shape.One 2)) then
          pure Shape.Round
        else
          pure other
        pure v'3
      pure v'4
    pure v'5
  return v'6

def turn.valid (input : Shape × Int) : Bool := (Shape.fits input.1) && (i32 input.2).isSome

def turn.inputs : List (Shape × Int) := [((Shape.Round), 0), ((Shape.Box (1) (1)), 1)]

def turn_never_stops : Prop := ∀ input : Shape × Int, turn.valid input = true → (turn input).isSome = true

end Turn
