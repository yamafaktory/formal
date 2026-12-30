namespace Named

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 10, 9, 11]

def Lang.decimal (n : Int) : List Char := (toString n).toList

def Lang.thenHeld {α : Type} (b : Bool) (x : α) : Option α := if b then some x else none

def Lang.thenRunOrStop {α : Type} (b : Bool) (f : Unit → Option α) : Option (Option α) :=
  if b then (f ()).map some else some none

def Lang.orEmpty {α : Type} (x : Option (List α)) : List α := x.getD []

def Lang.orZero (x : Option Int) : Int := x.getD 0

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

/-- code: code.rs named -/
def named (input : Int) : Option (List Char) := do
  let n : Int := input
  let small : (Option Int) := (Lang.thenHeld ((decide (n ≥ 0)) && (decide (n < 10))) n)
  let v'3 : Bool := (decide (n < 0))
  let v'2 := fun (_ : Unit) => do
    let v'1 ← (i32 (n + 1))
    return (Lang.decimal v'1)
  let v'4 ← (Lang.thenRunOrStop v'3 v'2)
  let word : (Option (List Char)) := v'4
  return ((Lang.orEmpty word) ++ (Lang.decimal (Lang.orZero small)))

def named.valid (input : Int) : Bool := (i32 input).isSome

def named.inputs : List Int := [0, 1]

def named_never_stops : Prop := ∀ input : Int, named.valid input = true → (named input).isSome = true

end Named
