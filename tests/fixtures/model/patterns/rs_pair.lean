namespace Pair

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4, 5, 6, 99, 98, 100]

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

/-- code: code.rs pair -/
def pair (input : (Int × Bool) × (Option Int)) : Option (Int × Bool) := do
  let p : Int × Bool := input.1
  let q : Option Int := input.2
  let a : Int := p.1
  let mut b : Bool := p.2
  let mut c : Int := p.1
  let v'1 : (Bool × Int) := ((!b), (i64.wrap (a + 1)))
  b := v'1.1
  c := v'1.2
  if (!(Option.isSome q)) then
    return (c, b)
  let z : Int := (Option.getD q default)
  let v'2 ← if (Option.isSome q) then
    let w : Int := (Option.getD q default)
    let v'3 ← if (decide (w > 3)) then
      pure (z != 5)
    else
      pure false
    pure v'3
  else
    pure false
  if v'2 then
    let w : Int := (Option.getD q default)
    return (w, b)
  if ((p.1 == 3) && (p.2 == true)) then
    c := 99
    pure ()
  let mut c'4 : Int := 5
  let v'5 : Int := c'4
  return (c, (decide (a < z)))

def pair.valid (input : (Int × Bool) × (Option Int)) : Bool := (i64 input.1.1).isSome && input.2.all (fun x0 => (i64 x0).isSome)

def pair.inputs : List ((Int × Bool) × (Option Int)) := [((0, false), some 0), ((1, true), some 1)]

def pair_never_stops : Prop := ∀ input : (Int × Bool) × (Option Int), pair.valid input = true → (pair input).isSome = true

end Pair
