namespace Totals

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.foldOrStop {α β : Type} (xs : List α) (y : β) (f : β → α → Option β) : Option β :=
  xs.foldlM f y

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

/-- code: code.rs totals -/
def totals (input : List Int) : Option (Int × Int) := do
  let xs : List Int := input
  let v'2 ← (Lang.foldOrStop (Lang.each xs (fun (v'1 : Int) => (u32.wrap v'1))) 0 (fun a b => (u32 (a + b))))
  let small : Int := v'2
  let odd : (List Int) := (Lang.those xs (fun (v'3 : Int) => ((Int.tmod v'3 2) == 1)))
  let v'4 ← (Lang.foldOrStop xs 0 (fun a b => (u8 (a + b))))
  let v'8 : (List Int) := odd
  let v'7 := fun (v'5 : Int) => do
    let v'6 ← (u32 ((u32.wrap v'5) + small))
    return v'6
  let v'9 ← (Lang.eachOrStop v'8 v'7)
  let v'10 ← (Lang.foldOrStop v'9 1 (fun a b => (u32 (a * b))))
  return (v'4, v'10)

def totals.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def totals.inputs : List (List Int) := [[0], [1]]

def totals_never_stops : Prop := ∀ input : List Int, totals.valid input = true → (totals input).isSome = true

end Totals
