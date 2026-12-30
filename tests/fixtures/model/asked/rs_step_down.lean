namespace StepDown

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs step_down -/
def step_down (input : (List Int) × Int) : Option ((Option Int) × (List Int)) := do
  let mut v : List Int := input.1
  let i : Int := input.2
  let v'1 : Int := 1
  let v'2 : (List Int) := v
  let v'3 : Int := i
  let v'4 : (Option Int) := (Lang.item v'2 v'3)
  let v'5 : (Option Int) := v'4
  if (Option.isNone v'5) then
    return (none, v)
  let v'6 : Int := (Option.getD v'5 default)
  let v'7 ← (u8 (v'6 + v'1))
  v := (List.set v (Int.toNat v'3) v'7)
  let v'8 : (List Int) := v
  let v'9 : (Option Int) := (List.getLast? v'8)
  let v'10 : (Option Int) := v'9
  if (Option.isNone v'10) then
    return (none, v)
  let v'11 : Int := (Option.getD v'10 default)
  let v'12 : Int := v'11
  let mut last : Int := v'12
  let v'13 ← (u8 (last - 1))
  last := v'13
  v := (List.set v (Int.toNat ((Int.ofNat (List.length v'8)) - 1)) last)
  return ((List.head? v), v)

def step_down.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (usize input.2).isSome

def step_down.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def step_down_never_stops : Prop := ∀ input : (List Int) × Int, step_down.valid input = true → (step_down input).isSome = true

end StepDown
