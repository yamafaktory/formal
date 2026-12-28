namespace Kind

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, -128, 127, 3, 4, 5, 6]

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

/-- code: code.go Kind -/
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

def Kind.valid (input : Int × Int) : Bool := (isize input.1).isSome && (i8 input.2).isSome

def Kind.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def Kind_never_stops : Prop := ∀ input : Int × Int, Kind.valid input = true → (Kind input).isSome = true

end Kind
