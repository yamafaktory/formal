namespace Three

def Int.samples : List Int := [0, 1, -1, 2, -128, 127, 5, 4, 6, 7, 8, 3]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def i8.wrap (n : Int) : Int := (n - (-128)) % 2 ^ 8 + (-128)

/-- code: code.go Three -/
def Three (input : Int × Int) : Option (Int × Int × Bool) := do
  let n : Int := input.1
  let m : Int := input.2
  let v'1 : (Int × Int × Bool) := (n, m, true)
  let mut a : Int := v'1.1
  let mut b : Int := v'1.2.1
  let mut c : Bool := v'1.2.2
  let v'2 ← (Lang.nonzero m)
  let v'3 : Int := (i8.wrap (Int.tdiv n v'2))
  if ((v'3 == 0) || (v'3 == 5) || (v'3 == 7)) then
    c := false
    pure ()
  else
    if ((v'3 == m) || (v'3 == (i8.wrap (-m)))) then
      a := (i8.wrap (a * 2))
      pure ()
    pure ()
  let v'4 : (Int × Int × Bool) := (b, a, (!c))
  a := v'4.1
  b := v'4.2.1
  c := v'4.2.2
  return (a, b, c)

def Three.valid (input : Int × Int) : Bool := (i8 input.1).isSome && (i8 input.2).isSome

def Three.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def Three_never_stops : Prop := ∀ input : Int × Int, Three.valid input = true → (Three input).isSome = true

end Three
