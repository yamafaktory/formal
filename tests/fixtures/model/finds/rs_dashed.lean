namespace Dashed

def Lang.splitWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  text.foldr (init := [[]]) fun c parts =>
    if f c then [] :: parts else (c :: parts.headD []) :: parts.tail

def Lang.joined (texts : List (List Char)) (part : List Char) : List Char :=
  part.intercalate texts

def Lang.replacedWhere (text : List Char) (f : Char → Bool) (other : List Char) : List Char :=
  joined (splitWhere text f) other

/-- code: code.rs dashed -/
def dashed (input : List Char) : Option ((List Char) × (List Char)) := do
  let text : List Char := input
  return ((Lang.replacedWhere text (fun (v'1 : Char) => (List.contains ['a', 'é'] v'1)) ("--".toList)), (Lang.replacedWhere text (fun (v'2 : Char) => (v'2 == 'b')) ([] : List Char)))

def dashed.inputs : List (List Char) := [[], ['a', '1'], ("--".toList), (("--".toList) ++ ['a', '1'])]

def dashed_never_stops : Prop := ∀ input : List Char, (dashed input).isSome = true

end Dashed
