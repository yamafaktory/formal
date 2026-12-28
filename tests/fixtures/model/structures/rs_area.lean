namespace Area

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, -2147483648, 2147483647, 3, 4, 7, 6, 8]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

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

def Shape.isLine : Shape → Bool
  | .Line _ _ => true
  | _ => false

def Shape.getLine : Shape → Int × Point
  | .Line x0 x1 => (x0, x1)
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

structure Pair where
  x0 : Int
  x1 : Bool
  deriving DecidableEq, Repr, Inhabited

def Pair.fits (p : Pair) : Bool := (i64 p.x0).isSome

structure Outer where
  p : Point
  n : Int
  deriving DecidableEq, Repr, Inhabited

def Outer.fits (p : Outer) : Bool := (Point.fits p.p) && (i64 p.n).isSome

def Point_norm (input : Point × Int) : Option Int := do
  let self : Point := input.1
  let k : Int := input.2
  return (i64.wrap (self.x + k))

def Point_new (input : Int) : Option Point := do
  let x : Int := input
  return ({ x := x, y := 7 } : Point)

/-- code: code.rs area -/
def area (input : Point × Shape) : Option Int := do
  let p : Point := input.1
  let s : Shape := input.2
  let q : Point := { p with x := 1 }
  let x : Int := p.x
  let z : Int := p.y
  let t : Pair := ({ x0 := 1, x1 := (decide (z > 0)) } : Pair)
  let mut r : Outer := ({ p := p, n := 2 } : Outer)
  r := { r with p.x := 3 }
  let v'1 ← (i64 (r.n + 1))
  r := { r with n := v'1 }
  let v'15 : Int ← if ((Shape.isRound s)) then
    let v'3 : Int ← if t.x1 then
      pure t.x0
    else
      let v'2 ← (i64 (r.p.x + r.n))
      pure v'2
    pure v'3
  else
    let v'4 ← if ((Shape.isBox s)) then
      let w : Int := (Shape.getBox s).1
      pure (decide (w > 3))
    else
      pure false
    let v'14 : Int ← if v'4 then
      let w : Int := (Shape.getBox s).1
      pure (Int.tdiv w 2)
    else
      let v'13 : Int ← if ((Shape.isBox s) && ((Shape.getBox s).1 == 1)) then
        let h : Int := (Shape.getBox s).2
        pure h
      else
        let v'12 : Int ← if ((Shape.isLine s) && (((Shape.getLine s).2.x == 3))) then
          let a : Int := (Shape.getLine s).1
          pure a
        else
          let v'11 : Int ← if ((Shape.isLine s)) then
            let v'5 ← Point_norm (q, x)
            pure v'5
          else
            let v'10 : Int ← if ((Shape.isOne s)) then
              let v : Int := (Shape.getOne s)
              pure (i64.wrap v)
            else
              let v'6 ← Point_norm (p, 3)
              let v'8 : Int := (Int.tdiv v'6 2)
              let v'7 ← Point_new (3)
              let v'9 ← (i64 (v'8 + v'7.x))
              pure v'9
            pure v'10
          pure v'11
        pure v'12
      pure v'13
    pure v'14
  return v'15

def area.valid (input : Point × Shape) : Bool := (Point.fits input.1) && (Shape.fits input.2)

def area.inputs : List (Point × Shape) := [((Point.mk (0) (0)), (Shape.Round)), ((Point.mk (1) (1)), (Shape.Box (1) (1)))]

def area_never_stops : Prop := ∀ input : Point × Shape, area.valid input = true → (area input).isSome = true

end Area
