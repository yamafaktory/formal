namespace Fill

def Int.samples : List Int := [0, 1, -1, 2, -128, 127, -9223372036854775808, 9223372036854775807, 9, 8, 10]

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def i8.wrap (n : Int) : Int := (n - (-128)) % 2 ^ 8 + (-128)

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

structure Head where
  Kind : Int
  Size : Int
  deriving DecidableEq, Repr, Inhabited

def Head.fits (p : Head) : Bool := (i8 p.Kind).isSome && (isize p.Size).isSome

structure Body where
  Head : Head
  Size : Int
  deriving DecidableEq, Repr, Inhabited

def Body.fits (p : Body) : Bool := (Head.fits p.Head) && (isize p.Size).isSome

def Celsius_Freezes (input : Int) : Option Bool := do
  let c : Int := input
  return (decide (c ≤ 0))

def Head_Total (input : Head) : Option Int := do
  let h : Head := input
  return (isize.wrap (h.Size + 9))

def Body_Freezes (input : Body) : Option Bool := do
  let b : Body := input
  let v'1 ← Celsius_Freezes (b.Head.Kind)
  let v'3 ← if v'1 then
    let v'2 ← Head_Total (b.Head)
    pure (decide (v'2 > b.Size))
  else
    pure false
  return v'3

/-- code: code.go Fill -/
def Fill (input : Int × Int × Int × Int × Bool) : Option Int := do
  let kind : Int := input.1
  let small : Int := input.2.1
  let large : Int := input.2.2.1
  let limit : Int := input.2.2.2.1
  let last : Bool := input.2.2.2.2
  let b : Body := ({ Head := ({ Kind := (i8.wrap kind), Size := small } : Head), Size := large } : Body)
  let v'4 ← Body_Freezes (b)
  if v'4 then
    let v'5 ← Head_Total (b.Head)
    return v'5
  return (isize.wrap (limit - b.Size))

def Fill.valid (input : Int × Int × Int × Int × Bool) : Bool := (i8 input.1).isSome && (isize input.2.1).isSome && (isize input.2.2.1).isSome && (isize input.2.2.2.1).isSome

def Fill.inputs : List (Int × Int × Int × Int × Bool) := [(0, 0, 0, 0, false), (1, 1, 1, 1, true)]

def Fill_never_stops : Prop := ∀ input : Int × Int × Int × Int × Bool, Fill.valid input = true → (Fill input).isSome = true

end Fill
