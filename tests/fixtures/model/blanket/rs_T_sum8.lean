namespace TSum8

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.fold {α β : Type} (xs : List α) (y : β) (f : β → α → β) : β := xs.foldl f y

def Lang.greater (a b : Int) : Int := max a b

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs T.sum8 -/
def T_sum8 (input : List Int) : Option Int := do
  let self : List Int := input
  return (Lang.fold self 1 (fun (v'1 : Int) (v'2 : Int) => (Lang.greater v'1 v'2)))

def T_sum8.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def T_sum8.inputs : List (List Int) := [[0], [1]]

def T_sum8_never_stops : Prop := ∀ input : List Int, T_sum8.valid input = true → (T_sum8 input).isSome = true

end TSum8
