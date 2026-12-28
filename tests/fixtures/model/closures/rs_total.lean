namespace Total

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.foldOrStop {α β : Type} (xs : List α) (y : β) (f : β → α → Option β) : Option β :=
  xs.foldlM f y

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs total -/
def total (input : (List Int) × Int) : Option Int := do
  let xs : List Int := input.1
  let k : Int := input.2
  let v'6 : Int := k
  let v'5 : (List Int) := xs
  let v'4 := fun (v'1 : Int) (v'2 : Int) => do
    let v'3 ← (i64 (v'1 + v'2))
    return v'3
  let v'7 ← (Lang.foldOrStop v'5 v'6 v'4)
  return v'7

def total.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def total.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def total_never_stops : Prop := ∀ input : (List Int) × Int, total.valid input = true → (total input).isSome = true

end Total
