namespace Kind

def Int.samples : List Int := [0, 1, -1, 2, 3, 4, 9, 8, 10, 5]

/-- code: code.py kind -/
def kind (input : Int × (Int × Bool)) : Option (Int × Bool) := do
  let n : Int := input.1
  let p : Int × Bool := input.2
  let v'1 : (Int × Bool) := p
  let mut a : Int := v'1.1
  let mut b : Bool := v'1.2
  if ((n == 1) || (n == 2)) then
    return (1, true)
  else
    if (n == (-3)) then
      a := 9
      pure ()
    else
      let v'2 ← if true then
        let x : Int := n
        pure (decide (x > 4))
      else
        pure false
      if v'2 then
        let x : Int := n
        return (x, false)
      else
        let v'3 : (Int × Bool) := (n, (!b))
        a := v'3.1
        b := v'3.2
        pure ()
      pure ()
    pure ()
  let v'4 : (Int × Int) := ((a + 1), a)
  a := v'4.1
  let c : Int := v'4.2
  return ((a + c), b)

def kind.inputs : List (Int × (Int × Bool)) := [(0, (0, false)), (1, (1, true))]

def kind_never_stops : Prop := ∀ input : Int × (Int × Bool), (kind input).isSome = true

end Kind
