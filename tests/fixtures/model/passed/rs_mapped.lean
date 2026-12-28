namespace Mapped

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4]

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def stepped (input : Int) : Option Int := do
  let n : Int := input
  let v'4 ← (i64 (n * 3))
  let v'5 ← (i64 (v'4 - 1))
  return v'5

/-- code: code.rs mapped -/
def mapped (input : (List Int) × Int) : Option (List Int) := do
  let xs : List Int := input.1
  let k : Int := input.2
  let base : Int := k
  let base'1 : Int := 0
  let v'9 : (List Int) := xs
  let v'8 := fun (v'2 : Int) => do
    if ((fun (v'3 : Int) => (decide (v'3 > base))) v'2) then
      let v'6 ← stepped (v'2)
      return v'6
    let v'7 ← (i64 (v'2 + base'1))
    return v'7
  let v'10 ← (Lang.eachOrStop v'9 v'8)
  let mut held : (List Int) := v'10
  let v'15 : (List Int) := held
  let v'14 ← (Lang.eachOrStop (Lang.those xs (fun (v'11 : Int) => ((fun (v'12 : Int) => (decide (v'12 > base))) v'11))) (fun (v'13 : Int) => stepped (v'13)))
  let v'16 : (List Int) := v'15
  held := (List.append v'16 v'14)
  let v'21 := fun (v'17 : Int) => do
    if ((fun (v'18 : Int) => (decide (v'18 > base))) v'17) then
      let v'19 ← stepped (v'17)
      return v'19
    let v'20 ← (i64 (v'17 + base'1))
    return v'20
  let v'22 ← (v'21 k)
  held := (held ++ [v'22])
  return held

def mapped.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def mapped.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def mapped_never_stops : Prop := ∀ input : (List Int) × Int, mapped.valid input = true → (mapped input).isSome = true

end Mapped
