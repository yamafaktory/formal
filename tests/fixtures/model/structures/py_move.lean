namespace Move

def Int.samples : List Int := [0, 1, -1, 2, 3, 4]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

structure Point where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

inductive Color where
  | RED
  | GREEN
  | BLUE
  deriving DecidableEq, Repr, Inhabited

def Point_norm (input : Point × Int) : Option Int := do
  let self : Point := input.1
  let k : Int := input.2
  return (self.x + k)

/-- code: code.py move -/
def move (input : Point × Color) : Option Point := do
  let p : Point := input.1
  let c : Color := input.2
  let q : Point := ({ x := 1, y := 2 } : Point)
  if (c == Color.RED) then
    return q
  if ((p.x == 1)) then
    let b : Int := p.y
    return ({ x := b, y := 1 } : Point)
  else
    if ((p.y == 0)) then
      let a : Int := p.x
      return ({ x := q.x, y := a } : Point)
    pure ()
  if ((p == q) || (c != Color.BLUE)) then
    let v'1 ← Point_norm (p, 3)
    let v'2 ← (Lang.nonzero p.x)
    return ({ x := v'1, y := (Int.fdiv p.y v'2) } : Point)
  return p

def move.inputs : List (Point × Color) := [((Point.mk (0) (0)), (Color.RED)), ((Point.mk (1) (1)), (Color.GREEN))]

def move_never_stops : Prop := ∀ input : Point × Color, (move input).isSome = true

end Move
