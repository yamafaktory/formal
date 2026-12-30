namespace Edges

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.digit (n : Int) : Bool := 48 ≤ n && n ≤ 57

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def Lang.anyOf {α : Type} (xs : List α) (f : α → Bool) : Bool := xs.any f

def Lang.startsWhere (text : List Char) (f : Char → Bool) : Bool := text.head?.any f

def Lang.endsWhere (text : List Char) (f : Char → Bool) : Bool := text.getLast?.any f

/-- code: code.rs edges -/
def edges (input : List Char) : Option (Bool × Bool × Bool × Bool) := do
  let text : List Char := input
  let v'10 : Bool := (Lang.endsWhere text (fun (v'1 : Char) => (List.contains ['a', 'é'] v'1)))
  let v'9 : Bool := (Lang.startsWhere text (fun (v'2 : Char) => (List.contains ['a', 'b'] v'2)))
  let v'8 : Bool := (Lang.endsWhere text (fun (v'3 : Char) => (Lang.digit (Lang.code v'3))))
  let v'6 : (List Char) := text
  let v'4 : (List Char) := ['x', 'é']
  let v'5 ← (Lang.cut v'4 0 (Int.ofNat (List.length v'4)))
  return (v'10, v'9, v'8, (Lang.anyOf v'6 (fun (v'7 : Char) => (List.contains v'5 v'7))))

def edges.inputs : List (List Char) := [[], ['a', '1']]

def edges_never_stops : Prop := ∀ input : List Char, (edges input).isSome = true

end Edges
