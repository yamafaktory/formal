namespace Parted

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

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def Lang.dropEnd {α : Type} (test : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile test).reverse

def Lang.trim (text : List Char) : List Char := dropEnd space (text.dropWhile space)

def Lang.mappedOrStop {α β : Type} (x : Option α) (f : α → Option β) : Option (Option β) :=
  match x with
  | some x => (f x).map some
  | none => some none

def Lang.mappedElse {α β : Type} (x : Option α) (g : Unit → β) (f : α → β) : β :=
  match x with
  | some x => f x
  | none => g ()

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.splitOnce (text part : List Char) : Option (List Char × List Char) :=
  (seek part text 0).map fun n => (text.take n, text.drop (n + part.length))

def Lang.splitOnceAt (text : List Char) (c : Char) : Option (List Char × List Char) :=
  splitOnce text [c]

def Lang.withHeld {α : Type} (xs : List α) (x : Option α) : List α := xs ++ x.toList

/-- code: code.rs parted -/
def parted (input : List Char) : Option (List (List Char)) := do
  let text : List Char := input
  let v'1 : ((List Char) × (List Char)) := (Option.getD (Lang.splitOnceAt text ':') (text, ([] : List Char)))
  let first : (List Char) := v'1.1
  let rest : (List Char) := v'1.2
  let held : (List (List Char)) := (Lang.mappedElse (Lang.splitOnceAt rest ',') (fun (_ : Unit) => []) (fun (v'2 : ((List Char) × (List Char))) => [v'2.1, v'2.2]))
  let mut found : (List (List Char)) := (Lang.each (Lang.each held (fun (v'3 : (List Char)) => (Lang.trim v'3))) (fun (v'4 : (List Char)) => v'4))
  let v'8 : (Option Int) := (Lang.bytePlaceOf text '!')
  let v'7 := fun (v'5 : Int) => do
    let v'6 ← (Lang.cutText text v'5 (Int.ofNat (Lang.size text)))
    return v'6
  let v'9 ← (Lang.mappedOrStop v'8 v'7)
  let more : (Option (List Char)) := v'9
  let v'10 : (List (List Char)) := found
  let v'11 : (List (List Char)) := (Lang.withHeld (Option.toList more) (some first))
  let v'12 : (List (List Char)) := v'10
  found := (List.append v'12 v'11)
  return found

def parted.inputs : List (List Char) := [[], ['a', '1']]

def parted_never_stops : Prop := ∀ input : List Char, (parted input).isSome = true

end Parted
