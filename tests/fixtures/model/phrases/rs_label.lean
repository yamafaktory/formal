namespace Label

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.decimal (n : Int) : List Char := (toString n).toList

def Lang.yesOrNo (b : Bool) : List Char := (if b then "true" else "false").toList

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs label -/
def label (input : (List Char) × Int) : Option (List Char) := do
  let name : List Char := input.1
  let «at» : Int := input.2
  let ok : Bool := (decide («at» > 1))
  let first : Char := (Option.getD (List.head? name) '?')
  return (("{".toList) ++ name ++ ("} ".toList) ++ (Lang.decimal (Int.ofNat (Lang.size name))) ++ (":".toList) ++ (Lang.decimal «at») ++ (" ".toList) ++ (Lang.decimal «at») ++ (Lang.yesOrNo ok) ++ [first] ++ ("§{}".toList) ++ ("é".toList))

def label.valid (input : (List Char) × Int) : Bool := (i64 input.2).isSome

def label.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1), (("§{}".toList), 1), ((("§{}".toList) ++ ['a', '1']), 1)]

def label_never_stops : Prop := ∀ input : (List Char) × Int, label.valid input = true → (label input).isSome = true

end Label
