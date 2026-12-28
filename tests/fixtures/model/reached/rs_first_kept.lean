namespace FirstKept

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.firstHeldOrStop {α β : Type} : List α → (α → Option (Option β)) → Option (Option β)
  | [], _ => some none
  | x :: xs, f => do
    match ← f x with
    | some y => some (some y)
    | none => firstHeldOrStop xs f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def first_kept.run (input : (List Int) × Int) : Option (Option Int) := do
  let items : List Int := input.1
  let n : Int := input.2
  let v'1 : (List Int) := items
  let v'5 := fun (v'2 : Int) => do
    let v'3 ← (Lang.nonzero n)
    let v'4 ← (u8 (Int.tdiv v'2 v'3))
    return (decide (v'4 > 1))
  let v'8 ← (Lang.firstHeldOrStop v'1 (fun (v'6 : Int) => (Option.map (fun v'7 => if v'7 then some v'6 else none) (v'5 v'6))))
  return v'8

/-- code: code.rs first_kept -/
def first_kept (input : (List Int) × Int) : List (Option Int) := (first_kept.run input).toList

def first_kept.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def first_kept.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def first_kept_never_stops : Prop := ∀ input : (List Int) × Int, first_kept.valid input = true → (first_kept.run input).isSome = true

end FirstKept
