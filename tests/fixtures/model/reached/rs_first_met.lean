namespace FirstMet

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs first_met -/
def first_met (input : (List Int) × Int) : Option ((Option Int) × Int) := do
  let items : List Int := input.1
  let k : Int := input.2
  let mut n : Int := 0
  let mut v'1 : (Option Int) := none
  for v'2 in items do
    let item : Int := v'2
    let v'3 ← (usize (n + 1))
    n := v'3
    let v'5 : (Option Int) ← if (decide (item > k)) then
      let v'4 ← (u8 (item - k))
      pure (some v'4)
    else
      pure none
    let v'6 : (Option Int) := v'5
    if (Option.isNone v'6) then
      continue
    v'1 := (some (Option.getD v'6 default))
    break
    pure ()
  let found : (Option Int) := v'1
  return (found, n)

def first_met.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def first_met.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def first_met_never_stops : Prop := ∀ input : (List Int) × Int, first_met.valid input = true → (first_met input).isSome = true

end FirstMet
