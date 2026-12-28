namespace ByMacros

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 7, 6, 8, 200, 199, 201]

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

structure Pair where
  x0 : Int
  x1 : Int
  deriving DecidableEq, Repr, Inhabited

def Pair.fits (p : Pair) : Bool := (u8 p.x0).isSome && (u8 p.x1).isSome

def Pair_first_one (input : Pair) : Option Int := do
  let self : Pair := input
  return self.x0

def Pair_second_one (input : Pair) : Option Int := do
  let self : Pair := input
  return self.x1

/-- code: code.rs by_macros -/
def by_macros (input : Int × Int) : Option (Int × Int × Int) := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← (u8 ((Int.tdiv a 2) + (Int.tdiv a 2)))
  let half : Int := (Int.tdiv v'1 2)
  let a_m0_712 : Int := a
  let a_m1_802 : Int := b
  let b_m1_802 : Int := 7
  let v'2 : Int ← if (decide (a_m1_802 > b_m1_802)) then
    pure a_m1_802
  else
    pure b_m1_802
  let b_m0_712 : Int := v'2
  let v'3 : Int ← if (decide (a_m0_712 > b_m0_712)) then
    pure a_m0_712
  else
    pure b_m0_712
  let top : Int := v'3
  let v'4 : (Int × Int) := (a, b)
  let mut x : Int := v'4.1
  let mut y : Int := v'4.2
  x := (u8.wrap (x + y))
  y := (u8.wrap (y + x))
  x := (u8.wrap (x + 200))
  let v'8 : Int := half
  let v'7 : Int := top
  let v'5 ← Pair_first_one (({ x0 := x, x1 := y } : Pair))
  let v'6 ← Pair_second_one (({ x0 := x, x1 := y } : Pair))
  return (v'8, v'7, (Lang.oneBits v'5 v'6))

def by_macros.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def by_macros.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def by_macros_never_stops : Prop := ∀ input : Int × Int, by_macros.valid input = true → (by_macros input).isSome = true

end ByMacros
