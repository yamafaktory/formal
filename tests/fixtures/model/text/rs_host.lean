namespace Host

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

def Lang.seek {α : Type} [BEq α] (part : List α) : List α → Nat → Option Nat
  | [], n => if part.isEmpty then some n else none
  | x :: xs, n => if part.isPrefixOf (x :: xs) then some n else seek part xs (n + 1)

def Lang.bytePlace (text part : List Char) : Option Int :=
  (seek part text 0).map fun n => Int.ofNat (size (text.take n))

def Lang.bytePlaceOf (text : List Char) (c : Char) : Option Int := bytePlace text [c]

def Lang.withoutStart {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isPrefixOf xs then some (xs.drop part.length) else none

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def Lang.dropEnd {α : Type} (test : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile test).reverse

def Lang.trim (text : List Char) : List Char := dropEnd space (text.dropWhile space)

def host.run (input : List Char) : Option (Option (List Char)) := do
  let url : List Char := input
  let v'1 : (Option (List Char)) := (Lang.withoutStart url ("http://".toList))
  if (Option.isNone v'1) then
    return none
  let rest : (List Char) := (Option.getD v'1 default)
  let v'2 : (Option Int) := (Lang.bytePlaceOf rest '/')
  let v'6 : (Option (List Char)) ← if (Option.isSome v'2) then
    let «at» : Int := (Option.getD v'2 default)
    let v'3 ← (Lang.cutText rest 0 «at»)
    pure (some v'3)
  else
    let v'4 ← if (Option.isNone v'2) then
      pure (List.isEmpty rest)
    else
      pure false
    let v'5 : (Option (List Char)) ← if v'4 then
      pure none
    else
      pure (some (Lang.trim rest))
    pure v'5
  return v'6

/-- code: code.rs host -/
def host (input : List Char) : List (Option (List Char)) := (host.run input).toList

def host.inputs : List (List Char) := [[], ['a', '1'], ("http://".toList), (("http://".toList) ++ ['a', '1'])]

def host_never_stops : Prop := ∀ input : List Char, (host.run input).isSome = true

end Host
