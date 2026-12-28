namespace Compared

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 3, 4]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

inductive Ordering where
  | Less
  | Equal
  | Greater
  deriving DecidableEq, Repr, Inhabited

def Ordering.isLess : Ordering → Bool
  | .Less => true
  | _ => false

def Ordering.isEqual : Ordering → Bool
  | .Equal => true
  | _ => false

def Ordering.isGreater : Ordering → Bool
  | .Greater => true
  | _ => false

/-- code: code.rs compared -/
def compared (input : Int × Int × (List Char) × (List Char)) : Option (Ordering × Bool × Int) := do
  let a : Int := input.1
  let b : Int := input.2.1
  let left : List Char := input.2.2.1
  let right : List Char := input.2.2.2
  let v'1 : Ordering := (if (decide (a < b)) then Ordering.Less else if (decide (a > b)) then Ordering.Greater else Ordering.Equal)
  let mut order : Ordering := (if (Ordering.isEqual v'1) then (if (decide (left < right)) then Ordering.Less else if (decide (left > right)) then Ordering.Greater else Ordering.Equal) else v'1)
  let v'2 : Ordering := (if (Ordering.isLess order) then Ordering.Greater else if (Ordering.isGreater order) then Ordering.Less else order)
  let v'4 : Int ← if ((Ordering.isLess v'2)) then
    pure 1
  else
    let v'3 : Int ← if ((Ordering.isEqual v'2)) then
      pure 2
    else
      pure 3
    pure v'3
  let size : Int := v'4
  let v'6 : Ordering := order
  let v'5 : Ordering := (if (decide (a < b)) then Ordering.Less else if (decide (a > b)) then Ordering.Greater else Ordering.Equal)
  return (v'6, (!(Ordering.isGreater v'5)), size)

def compared.valid (input : Int × Int × (List Char) × (List Char)) : Bool := (i32 input.1).isSome && (i32 input.2.1).isSome

def compared.inputs : List (Int × Int × (List Char) × (List Char)) := [(0, 0, [], []), (1, 1, ['a', '1'], ['a', '1'])]

def compared_never_stops : Prop := ∀ input : Int × Int × (List Char) × (List Char), compared.valid input = true → (compared input).isSome = true

end Compared
