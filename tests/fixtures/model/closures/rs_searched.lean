namespace Searched

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 12, 11, 13, 9, 8, 10]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.firstHeldOrStop {α β : Type} : List α → (α → Option (Option β)) → Option (Option β)
  | [], _ => some none
  | x :: xs, f => do
    match ← f x with
    | some y => some (some y)
    | none => firstHeldOrStop xs f

def Lang.firstOfOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option (Option α) :=
  firstHeldOrStop xs fun x => (f x).map fun held => if held then some x else none

def Lang.allOfOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option Bool :=
  (firstOfOrStop xs fun x => (f x).map (!·)).map Option.isNone

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs searched -/
def searched (input : (List Int) × Int) : Option ((Option Int) × Bool) := do
  let xs : List Int := input.1
  let k : Int := input.2
  let v'6 : (List Int) := xs
  let v'5 := fun (v'1 : Int) => do
    let v'2 ← (i64 (v'1 - k))
    let v'3 ← (Lang.nonzero v'2)
    let v'4 ← (i64 (Int.tdiv 12 v'3))
    return (decide (v'4 > 1))
  let v'7 ← (Lang.firstOfOrStop v'6 v'5)
  let first : (Option Int) := v'7
  let v'14 : (List Int) := xs
  let v'13 := fun (v'8 : Int) => do
    let v'12 ← if (v'8 != k) then
      let v'9 ← (i64 (v'8 - k))
      let v'10 ← (Lang.nonzero v'9)
      let v'11 ← (i64 (Int.tdiv 12 v'10))
      pure (decide (v'11 < 9))
    else
      pure false
    return v'12
  let v'15 ← (Lang.allOfOrStop v'14 v'13)
  let every : Bool := v'15
  return (first, every)

def searched.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def searched.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def searched_never_stops : Prop := ∀ input : (List Int) × Int, searched.valid input = true → (searched input).isSome = true

end Searched
