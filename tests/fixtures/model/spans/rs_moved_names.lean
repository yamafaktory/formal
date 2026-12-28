namespace MovedNames

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.eachOf {α β : Type} (xs : List α) (f : α → List β) : List β := xs.flatMap f

/-- code: code.rs moved_names -/
def moved_names (input : (List (List Char)) × (List (List Char)) × (List Char)) : Option (List (List Char)) := do
  let names : List (List Char) := input.1
  let ends : List (List Char) := input.2.1
  let scope : List Char := input.2.2
  return (Lang.eachOf names (fun (v'1 : (List Char)) => (Lang.each (Lang.those ends (fun (v'2 : (List Char)) => (v'2 != v'1))) (fun (v'3 : (List Char)) => (scope ++ v'1 ++ (".".toList) ++ v'3)))))

def moved_names.inputs : List ((List (List Char)) × (List (List Char)) × (List Char)) := [([[]], [[]], []), ([['a', '1']], [['a', '1']], ['a', '1'])]

def moved_names_never_stops : Prop := ∀ input : (List (List Char)) × (List (List Char)) × (List Char), (moved_names input).isSome = true

end MovedNames
