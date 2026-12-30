namespace BareSides

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def Lang.startsWhere (text : List Char) (f : Char → Bool) : Bool := text.head?.any f

def Lang.dropAroundWhere (s : List Char) (f : Char → Bool) : List Char :=
  ((s.dropWhile f).reverse.dropWhile f).reverse

def Lang.endsWhere (text : List Char) (f : Char → Bool) : Bool := text.getLast?.any f

def Lang.withoutStartWhere (text : List Char) (f : Char → Bool) : Option (List Char) :=
  if startsWhere text f then some (text.drop 1) else none

def Lang.withoutEndWhere (text : List Char) (f : Char → Bool) : Option (List Char) :=
  if endsWhere text f then some text.dropLast else none

/-- code: code.rs bare_sides -/
def bare_sides (input : List Char) : Option ((Option (List Char)) × (Option (List Char)) × (List Char)) := do
  let text : List Char := input
  return ((Lang.mapped (Lang.withoutStartWhere text (fun (v'1 : Char) => (List.contains ['a', 'é'] v'1))) (fun (v'2 : (List Char)) => v'2)), (Lang.mapped (Lang.withoutEndWhere text (fun (v'3 : Char) => (List.contains ['a', 'é'] v'3))) (fun (v'4 : (List Char)) => v'4)), (Lang.dropAroundWhere text (fun (v'5 : Char) => (List.contains ['a', 'é'] v'5))))

def bare_sides.inputs : List (List Char) := [[], ['a', '1']]

def bare_sides_never_stops : Prop := ∀ input : List Char, (bare_sides input).isSome = true

end BareSides
