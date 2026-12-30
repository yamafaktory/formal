namespace TrimmedLate

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def Lang.dropEnd {α : Type} (test : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile test).reverse

def Lang.trim (text : List Char) : List Char := dropEnd space (text.dropWhile space)

/-- code: code.rs trimmed_late -/
def trimmed_late (input : (List Char) × Bool) : Option Int := do
  let text : List Char := input.1
  let on : Bool := input.2
  let mut kept : (List Char) := default
  let v'1 : (List Char) ← if on then
    kept := (Lang.trim text)
    pure kept
  else
    pure text
  let subject : (List Char) := v'1
  return (Int.ofNat (Lang.size subject))

def trimmed_late.inputs : List ((List Char) × Bool) := [([], false), (['a', '1'], true)]

def trimmed_late_never_stops : Prop := ∀ input : (List Char) × Bool, (trimmed_late input).isSome = true

end TrimmedLate
