namespace Last

def Int.samples : List Int := [0, 1, -1, 2]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.between {α : Type} (xs : List α) (a b : Int) : List α :=
  let from_end (n : Int) : Nat := (if n < 0 then n + Int.ofNat xs.length else n).toNat
  (xs.take (from_end b)).drop (from_end a)

/-- code: code.py last -/
def last (input : (List Char) × Int) : Option (List Char) := do
  let text : List Char := input.1
  let «at» : Int := input.2
  let v'1 ← (Lang.item text (if «at» < 0 then «at» + Int.ofNat (List.length text) else «at»))
  return (([v'1] ++ (Lang.between text «at» (-1))) ++ ("\t\"A".toList))

def last.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1), (("\t\"A".toList), 1), ((("\t\"A".toList) ++ ['a', '1']), 1)]

def last_never_stops : Prop := ∀ input : (List Char) × Int, (last input).isSome = true

end Last
