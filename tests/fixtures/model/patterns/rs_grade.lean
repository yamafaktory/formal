namespace Grade

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, -2147483648, 2147483647, 100, 99, 101, 3, 4, 10, 9, 11, 5, 6, 8]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs grade -/
def grade (input : (Option Int) × Int) : Option Int := do
  let x : Option Int := input.1
  let y : Int := input.2
  let v'1 ← if (Option.isSome x) then
    let v : Int := (Option.getD x default)
    pure (decide (v > 100))
  else
    pure false
  let v'10 : Int ← if v'1 then
    let v : Int := (Option.getD x default)
    pure (Int.tdiv v 2)
  else
    let v'9 : Int ← if (((Option.isSome x) && ((Option.getD x default) == 0)) || (Option.isNone x)) then
      pure (-1)
    else
      let v'8 : Int ← if ((Option.isSome x) && ((Option.getD x default) == (-1))) then
        pure 3
      else
        let v'7 : Int ← if ((Option.isSome x) && ((decide ((Option.getD x default) ≥ 1)) && (decide ((Option.getD x default) ≤ 3)))) then
          let n : Int := (Option.getD x default)
          let v'2 ← (i64 (n + 10))
          pure v'2
        else
          let v'6 : Int ← if ((Option.isSome x) && ((decide ((Option.getD x default) ≥ 5)) && (decide ((Option.getD x default) < 9)))) then
            pure 4
          else
            let v : Int := (Option.getD x default)
            let v'5 : Int ← if (y == 2147483647) then
              pure 0
            else
              let v'4 : Int ← if (y == 1) then
                pure v
              else
                let v_'3 : Int := 7
                pure v_'3
              pure v'4
            pure v'5
          pure v'6
        pure v'7
      pure v'8
    pure v'9
  return v'10

def grade.valid (input : (Option Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i32 input.2).isSome

def grade.inputs : List ((Option Int) × Int) := [(some 0, 0), (some 1, 1)]

def grade_never_stops : Prop := ∀ input : (Option Int) × Int, grade.valid input = true → (grade input).isSome = true

end Grade
