namespace AnyAfter

def Int.samples : List Int := [0, 1, -1, 2, 255, 10, 9, 11, 3]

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

/-- code: code.rs any_after -/
def any_after (input : (List Int) × Int) : Option (Bool × Bool) := do
  let items : List Int := input.1
  let n : Int := input.2
  let v'1 : (List Int) := items
  let v'7 := fun (v'5 : Int) => do
    let v'6 ← (u8 (v'5 - n))
    return v'6
  let v'13 ← (Lang.firstHeldOrStop v'1 (Lang.after (Lang.after (fun (v'3 : Int) => (Option.map (fun v'4 => if v'4 then some v'3 else none) (some ((fun (v'2 : Int) => (decide (v'2 > 1))) v'3)))) (fun (v'8 : Int) => (Option.map some (v'7 v'8)))) (fun (v'11 : Int) => (Option.map (fun v'12 => if v'12 then some v'11 else none) (some ((fun (v'10 : Int) => (v'10 == 1)) v'11))))))
  let v'27 : Bool := (Option.isSome v'13)
  let v'14 : (List Int) := items
  let v'17 := fun (v'15 : Int) => do
    let v'16 ← (u8 (v'15 - n))
    return v'16
  let v'23 := fun (v'20 : Int) => do
    let v'21 ← (Lang.nonzero v'20)
    let v'22 ← (u8 (Int.tdiv 10 v'21))
    return (decide (v'22 > 2))
  let v'26 ← (Lang.firstHeldOrStop v'14 (Lang.after (fun (v'18 : Int) => (Option.map some (v'17 v'18))) (fun (v'24 : Int) => (Option.map (fun v'25 => if v'25 then none else some v'24) (v'23 v'24)))))
  return (v'27, (Option.isNone v'26))

def any_after.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def any_after.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def any_after_never_stops : Prop := ∀ input : (List Int) × Int, any_after.valid input = true → (any_after input).isSome = true

end AnyAfter
