namespace Split

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3]

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs split -/
def split (input : List Int) : Option (Int × (List Int)) := do
  let xs : List Int := input
  let v'4 : (Int × (List Int)) ← if ((xs.length == 0)) then
    pure (0, [])
  else
    let v'3 : (Int × (List Int)) ← if ((xs.length == 1)) then
      let only : Int := (xs[0]!)
      pure (only, [1])
    else
      let v'2 : (Int × (List Int)) ← if ((decide (xs.length ≥ 1)) && ((xs[0]!) == 1)) then
        let rest : (List Int) := ((xs.drop 1).take (xs.length - 1))
        pure (1, rest)
      else
        let v'1 : (Int × (List Int)) ← if ((decide (xs.length ≥ 2)) && ((xs[xs.length - 1]!) == 0)) then
          let first : Int := (xs[0]!)
          let middle : (List Int) := ((xs.drop 1).take (xs.length - 2))
          pure (first, middle)
        else
          let a : Int := (xs[xs.length - 2]!)
          pure (a, [2])
        pure v'1
      pure v'2
    pure v'3
  return v'4

def split.valid (input : List Int) : Bool := input.all (fun x0 => (i64 x0).isSome)

def split.inputs : List (List Int) := [[0], [1]]

def split_never_stops : Prop := ∀ input : List Int, split.valid input = true → (split input).isSome = true

end Split
