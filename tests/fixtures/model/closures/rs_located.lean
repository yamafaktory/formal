namespace Located

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 12, 11, 13]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.firstHeldOrStop {α β : Type} : List α → (α → Option (Option β)) → Option (Option β)
  | [], _ => some none
  | x :: xs, f => do
    match ← f x with
    | some y => some (some y)
    | none => firstHeldOrStop xs f

def Lang.placeWhereOrStop {α : Type} (xs : List α) (f : α → Option Bool) :
    Option (Option Int) :=
  firstHeldOrStop xs.zipIdx fun (x, i) =>
    (f x).map fun held => if held then some (Int.ofNat i) else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs located -/
def located (input : (List Int) × Int) : Option ((Option Int) × (Option Int)) := do
  let xs : List Int := input.1
  let k : Int := input.2
  let v'6 : (List Int) := xs
  let v'5 := fun (v'1 : Int) => do
    let v'2 ← (i64 (v'1 - k))
    let v'3 ← (Lang.nonzero v'2)
    let v'4 ← (i64 (Int.tdiv 12 v'3))
    return (v'4 == 12)
  let v'7 ← (Lang.placeWhereOrStop v'6 v'5)
  let «at» : (Option Int) := v'7
  let v'11 : (List Int) := xs
  let v'10 := fun (v'8 : Int) => do
    if (decide (v'8 > k)) then
      let v'9 ← (i64 (v'8 - k))
      return (some v'9)
    return none
  let v'12 ← (Lang.firstHeldOrStop v'11 v'10)
  let held : (Option Int) := v'12
  return («at», held)

def located.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def located.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def located_never_stops : Prop := ∀ input : (List Int) × Int, located.valid input = true → (located input).isSome = true

end Located
