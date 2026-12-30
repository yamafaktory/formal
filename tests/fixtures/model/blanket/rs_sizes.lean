namespace Sizes

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.mappedOr {α β : Type} (x : Option α) (y : β) (f : α → β) : β := (x.map f).getD y

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.fold {α β : Type} (xs : List α) (y : β) (f : β → α → β) : β := xs.foldl f y

def Lang.lesser (a b : Int) : Int := min a b

def Lang.greater (a b : Int) : Int := max a b

/-- code: code.rs sizes -/
def sizes (input : (List (List Char)) × (Option (List Char))) : Option ((List Int) × Int × Int) := do
  let words : List (List Char) := input.1
  let more : Option (List Char) := input.2
  let sizes : (List Int) := (Lang.each words (fun (v'1 : (List Char)) => (Int.ofNat (Lang.size v'1))))
  let most : Int := (Lang.fold sizes 0 (fun (v'2 : Int) (v'3 : Int) => (Lang.greater v'2 v'3)))
  return (sizes, (Lang.mappedOr more most (fun (v'4 : (List Char)) => (Int.ofNat (Lang.size v'4)))), (Lang.fold [3, 9, 4] 5 (fun (v'5 : Int) (v'6 : Int) => (Lang.lesser v'5 v'6))))

def sizes.inputs : List ((List (List Char)) × (Option (List Char))) := [([[]], some []), ([['a', '1']], some ['a', '1'])]

def sizes_never_stops : Prop := ∀ input : (List (List Char)) × (Option (List Char)), (sizes input).isSome = true

end Sizes
