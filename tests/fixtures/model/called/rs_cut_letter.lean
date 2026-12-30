namespace CutLetter

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615]

def Lang.afterBytes : List Char → Int → Option (List Char)
  | rest, 0 => some rest
  | [], _ => none
  | c :: rest, n =>
    if n < Int.ofNat c.utf8Size then none else afterBytes rest (n - Int.ofNat c.utf8Size)

def Lang.cutAt (text : List Char) (n : Int) : Option (List Char × List Char) := do
  let rest ← afterBytes text n
  some (text.take (text.length - rest.length), rest)

def Lang.letterAt (text : List Char) (n : Int) : Option Char :=
  (cutAt text n).bind fun (_, b) => b.head?

def Lang.withoutLetter (text : List Char) (n : Int) : Option (List Char) :=
  (cutAt text n).bind fun (a, b) => if b.isEmpty then none else some (a ++ b.tail)

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs cut_letter -/
def cut_letter (input : (List Char) × Int) : Option ((List Char) × Char) := do
  let mut s : List Char := input.1
  let n : Int := input.2
  let mut s'1 : (List Char) := s
  let v'2 : (List Char) := s'1
  let v'3 : (List Char) := v'2
  let v'4 ← (Lang.letterAt v'3 n)
  let v'5 ← (Lang.withoutLetter v'3 n)
  let v'6 : Char := v'4
  s'1 := v'5
  let c : Char := v'6
  return (s'1, c)

def cut_letter.valid (input : (List Char) × Int) : Bool := (usize input.2).isSome

def cut_letter.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1)]

def cut_letter_never_stops : Prop := ∀ input : (List Char) × Int, cut_letter.valid input = true → (cut_letter input).isSome = true

end CutLetter
