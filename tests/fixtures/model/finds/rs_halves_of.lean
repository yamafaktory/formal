namespace HalvesOf

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def Lang.splitOnceWhere (text : List Char) (f : Char → Bool) : Option (List Char × List Char) :=
  (text.findIdx? f).map fun n => (text.take n, text.drop (n + 1))

def Lang.splitLastWhere (text : List Char) (f : Char → Bool) : Option (List Char × List Char) :=
  (splitOnceWhere text.reverse f).map fun (b, a) => (a.reverse, b.reverse)

/-- code: code.rs halves_of -/
def halves_of (input : List Char) : Option ((Option ((List Char) × (List Char))) × (Option ((List Char) × (List Char)))) := do
  let text : List Char := input
  return ((Lang.mapped (Lang.splitOnceWhere text (fun (v'1 : Char) => (List.contains ['a', 'é'] v'1))) (fun (v'2 : ((List Char) × (List Char))) => (v'2.1, v'2.2))), (Lang.mapped (Lang.splitLastWhere text (fun (v'3 : Char) => (List.contains ['a', 'é'] v'3))) (fun (v'4 : ((List Char) × (List Char))) => (v'4.1, v'4.2))))

def halves_of.inputs : List (List Char) := [[], ['a', '1']]

def halves_of_never_stops : Prop := ∀ input : List Char, (halves_of input).isSome = true

end HalvesOf
