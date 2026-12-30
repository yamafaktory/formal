namespace Middle

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.afterBytes : List Char → Int → Option (List Char)
  | rest, 0 => some rest
  | [], _ => none
  | c :: rest, n =>
    if n < Int.ofNat c.utf8Size then none else afterBytes rest (n - Int.ofNat c.utf8Size)

def Lang.cutText (text : List Char) (a b : Int) : Option (List Char) := do
  if b < a then none
  let from_a ← afterBytes text a
  let from_b ← afterBytes text b
  some (from_a.take (from_a.length - from_b.length))

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs middle -/
def middle (input : (List Char) × Int × Int) : Option (List Char) := do
  let text : List Char := input.1
  let «from» : Int := input.2.1
  let to : Int := input.2.2
  let v'1 ← (Lang.cutText text «from» to)
  let v'2 ← (Lang.cutText text to (Int.ofNat (Lang.size text)))
  return (v'1 ++ v'2)

def middle.valid (input : (List Char) × Int × Int) : Bool := (usize input.2.1).isSome && (usize input.2.2).isSome

def middle.inputs : List ((List Char) × Int × Int) := [([], 0, 0), (['a', '1'], 1, 1)]

def middle_never_stops : Prop := ∀ input : (List Char) × Int × Int, middle.valid input = true → (middle input).isSome = true

end Middle
