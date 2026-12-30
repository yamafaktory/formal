namespace FirstLarge

def Int.samples : List Int := [0, 1, -1, 2, 255, 100, 99, 101]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.firstHeldOrStop {α β : Type} : List α → (α → Option (Option β)) → Option (Option β)
  | [], _ => some none
  | x :: xs, f => do
    match ← f x with
    | some y => some (some y)
    | none => firstHeldOrStop xs f

def Lang.after {α β γ : Type} (f : α → Option (Option β)) (g : β → Option (Option γ)) (x : α) :
    Option (Option γ) := do
  match ← f x with
  | some y => g y
  | none => some none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def first_large.run (input : (List Int) × Int) : Option (Option Int) := do
  let items : List Int := input.1
  let n : Int := input.2
  let v'1 : (List Int) := items
  let v'5 := fun (v'2 : Int) => do
    let v'3 ← (Lang.nonzero v'2)
    let v'4 ← (u8 (Int.tdiv 100 v'3))
    return v'4
  let v'11 ← (Lang.firstHeldOrStop v'1 (Lang.after (fun (v'6 : Int) => (Option.map some (v'5 v'6))) (fun (v'9 : Int) => (Option.map (fun v'10 => if v'10 then some v'9 else none) (some ((fun (v'8 : Int) => (decide (v'8 > n))) v'9))))))
  return v'11

/-- code: code.rs first_large -/
def first_large (input : (List Int) × Int) : List (Option Int) := (first_large.run input).toList

def first_large.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def first_large.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def first_large_never_stops : Prop := ∀ input : (List Int) × Int, first_large.valid input = true → (first_large.run input).isSome = true

end FirstLarge
