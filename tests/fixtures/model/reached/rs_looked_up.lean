namespace LookedUp

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 9, 8, 10, 3]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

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

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

def looked_up.run (input : (List Int) × (List Int)) : Option (Option Int) := do
  let items : List Int := input.1
  let places : List Int := input.2
  let v'1 : (List Int) := places
  let v'5 := fun (v'2 : Int) => do
    let v'4 : (Option Int) ← if (decide (v'2 > 9)) then
      pure none
    else
      let v'3 ← (Lang.item items v'2)
      pure (some v'3)
    return v'4
  let v'13 := fun (v'11 : Int) => Id.run do
    let v'12 : (Option Int) ← if (decide (v'11 > 2)) then
      pure (some (Int.tdiv v'11 2))
    else
      pure none
    return v'12
  let v'16 ← (Lang.firstHeldOrStop v'1 (Lang.after (Lang.after (fun (v'6 : Int) => (v'5 v'6)) (fun (v'9 : Int) => (Option.map some (some ((fun (v'8 : Int) => (usize.wrap v'8)) v'9))))) (fun (v'14 : Int) => (some (v'13 v'14)))))
  return v'16

/-- code: code.rs looked_up -/
def looked_up (input : (List Int) × (List Int)) : List (Option Int) := (looked_up.run input).toList

def looked_up.valid (input : (List Int) × (List Int)) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (usize x0).isSome)

def looked_up.inputs : List ((List Int) × (List Int)) := [([0], [0]), ([1], [1])]

def looked_up_never_stops : Prop := ∀ input : (List Int) × (List Int), looked_up.valid input = true → (looked_up.run input).isSome = true

end LookedUp
