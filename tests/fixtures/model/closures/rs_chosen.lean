namespace Chosen

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4, 12, 11, 13, 5, 6]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.mappedOrStop {α β : Type} (x : Option α) (f : α → Option β) : Option (Option β) :=
  match x with
  | some x => (f x).map some
  | none => some none

def Lang.chained {α β : Type} (x : Option α) (f : α → Option β) : Option β := x.bind f

def Lang.passed {α : Type} (x : Option α) (f : α → Bool) : Option α := x.filter f

def Lang.anyHeldOrStop {α : Type} (x : Option α) (f : α → Option Bool) : Option (Bool) :=
  match x with
  | some x => f x
  | none => some false

def Lang.eachHeld {α : Type} (x : Option α) (f : α → Bool) : Bool := x.all f

def Lang.mappedOrOrStop {α β : Type} (x : Option α) (y : β) (f : α → Option β) : Option (β) :=
  match x with
  | some x => f x
  | none => some y

def Lang.heldElseOrStop {α : Type} (x : Option α) (f : Unit → Option α) : Option (α) := match x with
  | some x => some x
  | none => f ()

def Lang.orElseOrStop {α : Type} (x : Option α) (f : Unit → Option (Option α)) :
    Option (Option α) :=
  match x with
  | some x => some (some x)
  | none => f ()

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs chosen -/
def chosen (input : (Option Int) × Int) : Option (Int × Bool) := do
  let x : Option Int := input.1
  let k : Int := input.2
  let next : (Option Int) := (Lang.passed (Lang.chained x (fun (v'1 : Int) => (i64 (v'1 + k)))) (fun (v'2 : Int) => (decide (v'2 > 3))))
  let v'7 : (Option Int) := next
  let v'6 := fun (v'3 : Int) => do
    let v'4 ← (Lang.nonzero v'3)
    let v'5 ← (i64 (Int.tdiv 12 v'4))
    return (decide (v'5 > 1))
  let v'8 ← (Lang.anyHeldOrStop v'7 v'6)
  let far : Bool := (v'8 || (Lang.eachHeld x (fun (v'9 : Int) => (decide (v'9 > k)))))
  let v'14 : (Option Int) := next
  let v'13 := fun (v'10 : Int) => do
    let v'11 ← (Lang.nonzero k)
    let v'12 ← (i64 (Int.tdiv v'10 v'11))
    return v'12
  let v'15 ← (Lang.mappedOrStop v'14 v'13)
  let v'21 := fun (_ : Unit) => do
    let v'19 : (Option Int) := x
    let v'18 := fun (v'16 : Int) => do
      let v'17 ← (i64 (Int.tdiv v'16 5))
      return (Int.tmod v'16 5)
    let v'20 ← (Lang.mappedOrStop v'19 v'18)
    return v'20
  let v'22 ← (Lang.orElseOrStop v'15 v'21)
  let v'24 := fun (_ : Unit) => do
    let v'23 ← (i64 (k + 1))
    return v'23
  let v'25 ← (Lang.heldElseOrStop v'22 v'24)
  let held : Int := v'25
  let v'33 : Int := held
  let v'30 : Int := k
  let v'29 : (Option Int) := x
  let v'28 := fun (v'26 : Int) => do
    let v'27 ← (i64 (Int.tdiv v'26 2))
    return v'27
  let v'31 ← (Lang.mappedOrOrStop v'29 v'30 v'28)
  let v'32 ← (i64 (Int.tdiv v'31 2))
  let v'34 ← (i64 (v'33 + v'32))
  return (v'34, far)

def chosen.valid (input : (Option Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def chosen.inputs : List ((Option Int) × Int) := [(some 0, 0), (some 1, 1)]

def chosen_never_stops : Prop := ∀ input : (Option Int) × Int, chosen.valid input = true → (chosen input).isSome = true

end Chosen
