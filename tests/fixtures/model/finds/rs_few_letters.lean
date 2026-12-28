namespace FewLetters

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615]

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.splitOnceWhere (text : List Char) (f : Char → Bool) : Option (List Char × List Char) :=
  (text.findIdx? f).map fun n => (text.take n, text.drop (n + 1))

def Lang.splitUpToFrom (f : Char → Bool) : Nat → List Char → Int → List (List Char)
  | 0, text, _ => [text]
  | fuel + 1, text, n =>
    if n ≤ 1 then [text] else
      match splitOnceWhere text f with
      | some (first, rest) => first :: splitUpToFrom f fuel rest (n - 1)
      | none => [text]

def Lang.splitUpToWhere (text : List Char) (n : Int) (f : Char → Bool) : List (List Char) :=
  if n ≤ 0 then [] else splitUpToFrom f text.length text n

def Lang.splitBackUpToWhere (text : List Char) (n : Int) (f : Char → Bool) : List (List Char) :=
  (splitUpToWhere text.reverse n f).map List.reverse

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs few_letters -/
def few_letters (input : (List Char) × Int) : Option ((List (List Char)) × (List (List Char))) := do
  let text : List Char := input.1
  let n : Int := input.2
  return ((Lang.each (Lang.splitUpToWhere text n (fun (v'1 : Char) => (List.contains ['a', 'é'] v'1))) (fun (v'2 : (List Char)) => v'2)), (Lang.each (Lang.splitBackUpToWhere text n (fun (v'3 : Char) => ('a' == v'3))) (fun (v'4 : (List Char)) => v'4)))

def few_letters.valid (input : (List Char) × Int) : Bool := (usize input.2).isSome

def few_letters.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1)]

def few_letters_never_stops : Prop := ∀ input : (List Char) × Int, few_letters.valid input = true → (few_letters input).isSome = true

end FewLetters
