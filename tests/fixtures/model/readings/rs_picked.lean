namespace Picked

def Int.samples : List Int := [0, 1, -1, 2, 255, 9, 8, 10]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs picked -/
def picked (input : (Option Int) × (Option Int)) : Option Int := do
  let left : Option Int := input.1
  let right : Option Int := input.2
  let v'1 : ((Option Int) × (Option Int)) := (left, right)
  let v'2 ← if ((Option.isSome v'1.1) && (Option.isNone v'1.2)) then
    let n : Int := (Option.getD v'1.1 default)
    pure (decide (n > 9))
  else
    pure false
  let v'7 : Int ← if v'2 then
    let n : Int := (Option.getD v'1.1 default)
    pure n
  else
    let v'3 ← if ((Option.isNone v'1.1) && (Option.isSome v'1.2)) then
      let n : Int := (Option.getD v'1.2 default)
      pure (decide (n > 9))
    else
      pure false
    let v'6 : Int ← if v'3 then
      let n : Int := (Option.getD v'1.2 default)
      pure n
    else
      let v'5 : Int ← if ((Option.isSome v'1.1) && (Option.isSome v'1.2)) then
        let a : Int := (Option.getD v'1.1 default)
        let b : Int := (Option.getD v'1.2 default)
        pure (max a b)
      else
        let v'4 : Int ← if (((Option.isSome v'1.1)) || ((Option.isSome v'1.2))) then
          pure 1
        else
          pure 0
        pure v'4
      pure v'5
    pure v'6
  return v'7

def picked.valid (input : (Option Int) × (Option Int)) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (u8 x0).isSome)

def picked.inputs : List ((Option Int) × (Option Int)) := [(some 0, some 0), (some 1, some 1)]

def picked_never_stops : Prop := ∀ input : (Option Int) × (Option Int), picked.valid input = true → (picked input).isSome = true

end Picked
