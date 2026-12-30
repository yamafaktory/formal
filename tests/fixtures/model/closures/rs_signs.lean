namespace Signs

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 7, 6, 8, 3, 4]

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs signs -/
def signs (input : (List Int) × Int) : Option (List Bool) := do
  let xs : List Int := input.1
  let k : Int := input.2
  let v'3 : (List Int) := xs
  let v'2 := fun (v'1 : Int) => Id.run do
    let rest : Int := (Int.tmod v'1 7)
    if (rest == k) then
      return true
    return (decide (rest > 3))
  return (Lang.each v'3 v'2)

def signs.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def signs.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def signs_never_stops : Prop := ∀ input : (List Int) × Int, signs.valid input = true → (signs input).isSome = true

end Signs
