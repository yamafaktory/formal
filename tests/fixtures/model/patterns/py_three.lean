namespace Three

def Int.samples : List Int := [0, 1, -1, 2, 3, 4]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

/-- code: code.py three -/
def three (input : Int × Int) : Option (Int × Int × Bool) := do
  let n : Int := input.1
  let m : Int := input.2
  let v'1 : (Int × Int × Bool) := (n, m, true)
  let mut a : Int := v'1.1
  let mut b : Int := v'1.2.1
  let mut c : Bool := v'1.2.2
  let v'2 : (Int × Int) := (a, b)
  if (((v'2.1 == 1) && (v'2.2 == 2)) || ((v'2.1 == 2) && (v'2.2 == 1)) || ((v'2.1 == 0) && (v'2.2 == 0))) then
    c := false
    pure ()
  else
    if ((v'2.2 == 3)) then
      let x : Int := v'2.1
      a := (x + 1)
      pure ()
    else
      let v'3 ← (Lang.nonzero m)
      b := (Int.fdiv a v'3)
      pure ()
    pure ()
  let v'4 : (Int × Int × Bool) := (b, a, (!c))
  a := v'4.1
  b := v'4.2.1
  c := v'4.2.2
  return (a, b, c)

def three.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def three_never_stops : Prop := ∀ input : Int × Int, (three input).isSome = true

end Three
