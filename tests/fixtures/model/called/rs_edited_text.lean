namespace EditedText

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.afterBytes : List Char → Int → Option (List Char)
  | rest, 0 => some rest
  | [], _ => none
  | c :: rest, n =>
    if n < Int.ofNat c.utf8Size then none else afterBytes rest (n - Int.ofNat c.utf8Size)

def Lang.upper (n : Int) : Bool := 65 ≤ n && n ≤ 90

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def Lang.toLower (c : Char) : Char := if upper (code c) then Char.ofNat (c.toNat + 32) else c

def Lang.allLower (text : List Char) : List Char := text.map toLower

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.cutAt (text : List Char) (n : Int) : Option (List Char × List Char) := do
  let rest ← afterBytes text n
  some (text.take (text.length - rest.length), rest)

def Lang.sameLetters (a b : List Char) : Bool := allLower a == allLower b

def Lang.isBoundary (text : List Char) (n : Int) : Bool :=
  (List.range (text.length + 1)).any fun k => Int.ofNat (size (text.take k)) == n

def Lang.withText (text : List Char) (n : Int) (part : List Char) : Option (List Char) :=
  (cutAt text n).map fun (a, b) => a ++ part ++ b

def Lang.withLetter (text : List Char) (n : Int) (c : Char) : Option (List Char) :=
  withText text n [c]

def Lang.cutTo (text : List Char) (n : Int) : Option (List Char) :=
  if n ≥ Int.ofNat (size text) then some text else (cutAt text n).map (·.1)

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs edited_text -/
def edited_text (input : (List Char) × Int) : Option ((List (List Char)) × (List Bool)) := do
  let s : List Char := input.1
  let n : Int := input.2
  let mut a : (List Char) := s
  let v'1 : (List Char) := a
  let v'2 : (List Char) := v'1
  let v'3 ← (Lang.withLetter v'2 n 'é')
  a := v'3
  let mut b : (List Char) := s
  let v'4 : (List Char) := b
  let v'5 : (List Char) := ("xy".toList)
  let v'6 : (List Char) := v'4
  let v'7 ← (Lang.withText v'6 n v'5)
  b := v'7
  let mut c : (List Char) := s
  let v'8 : (List Char) := c
  let v'9 : (List Char) := v'8
  let v'10 ← (Lang.cutTo v'9 n)
  c := v'10
  let mut d : (List Char) := s
  let v'11 : (List Char) := d
  let v'12 : Unit := ()
  let v'13 : (List Char) := v'11
  d := (Lang.those v'13 (fun (v'14 : Char) => (v'14 != 'a')))
  return ([a, b, c, d], [(Lang.isBoundary s n), (Lang.sameLetters s ("A1".toList))])

def edited_text.valid (input : (List Char) × Int) : Bool := (usize input.2).isSome

def edited_text.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1), (("xy".toList), 1), ((("xy".toList) ++ ['a', '1']), 1), (("A1".toList), 1), ((("A1".toList) ++ ['a', '1']), 1)]

def edited_text_never_stops : Prop := ∀ input : (List Char) × Int, edited_text.valid input = true → (edited_text input).isSome = true

end EditedText
