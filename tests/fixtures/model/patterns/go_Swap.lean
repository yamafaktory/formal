namespace Swap

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4, 5, 6]

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def Kind (input : Int × Int) : Option (Int × Bool) := do
  let n : Int := input.1
  let m : Int := input.2
  let mut r : Int := 0
  if ((n == 1) || (n == 2)) then
    return (1, true)
  else
    if (n == 3) then
      r := (isize.wrap m)
      pure ()
    else
      r := 5
      pure ()
    pure ()
  if ((decide (n > 3)) && (decide (m < 0))) then
    r := (isize.wrap (r + 1))
    pure ()
  else
    if (decide (n < 2)) then
      r := (isize.wrap (r - 1))
      pure ()
    pure ()
  let k : Int := (isize.wrap (n + 1))
  if (k == 1) then
    r := (isize.wrap (r * 2))
    pure ()
  return (r, (m == 3))

/-- code: code.go Swap -/
def Swap (input : Int × Int) : Option Int := do
  let n : Int := input.1
  let m : Int := input.2
  let v'1 : (Int × Int) := (m, n)
  let mut a : Int := v'1.1
  let mut b : Int := v'1.2
  let v'2 : (Int × Int) := (b, a)
  a := v'2.1
  b := v'2.2
  let v'3 ← Kind (a, 3)
  let ok : Bool := v'3.2
  let n'4 : Int := b
  if ((decide (n'4 > 1)) && ok) then
    return (isize.wrap (n'4 - a))
  for v'5 in (Lang.range 0 3) do
    let mut i : Int := v'5
    let v'6 : Int := i
    if (v'6 == 1) then
      continue
    a := (isize.wrap (a + i))
    pure ()
  return (isize.wrap ((isize.wrap (a - n)) + b))

def Swap.valid (input : Int × Int) : Bool := (isize input.1).isSome && (isize input.2).isSome

def Swap.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def Swap_never_stops : Prop := ∀ input : Int × Int, Swap.valid input = true → (Swap input).isSome = true

end Swap
