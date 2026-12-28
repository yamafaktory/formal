namespace Signs

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 7, 6, 8, 3, 4]

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs signs -/
def signs (input : (List Int) × Int) : Option (List Bool) := do
  let xs : List Int := input.1
  let k : Int := input.2
  let v'4 : (List Int) := xs
  let v'3 := fun (v'1 : Int) => do
    let v'2 ← (i64 (Int.tdiv v'1 7))
    let rest : Int := (Int.tmod v'1 7)
    if (rest == k) then
      return true
    return (decide (rest > 3))
  let v'5 ← (Lang.eachOrStop v'4 v'3)
  return v'5

def signs.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def signs.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def signs_never_stops : Prop := ∀ input : (List Int) × Int, signs.valid input = true → (signs input).isSome = true

end Signs
