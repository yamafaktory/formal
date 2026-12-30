namespace Kept

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def halved (input : Int × Int) : Option Int := do
  let n : Int := input.1
  let «by» : Int := input.2
  let v'3 ← (Lang.nonzero «by»)
  let v'4 ← (i64 (Int.tdiv n v'3))
  return v'4

/-- code: code.rs kept -/
def kept (input : (List Int) × Int) : Option (List Int) := do
  let xs : List Int := input.1
  let k : Int := input.2
  let v'7 : (List Int) := (Lang.those xs (fun (v'1 : Int) => (v'1 != k)))
  let v'6 := fun (v'2 : Int) => do
    let v'5 ← halved (v'2, k)
    return v'5
  let v'8 ← (Lang.eachOrStop v'7 v'6)
  return v'8

def kept.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def kept.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def kept_never_stops : Prop := ∀ input : (List Int) × Int, kept.valid input = true → (kept input).isSome = true

end Kept
