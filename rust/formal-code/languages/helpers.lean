opaque Lang.afterCall {α : Type} (n : Int) (call : String) (got : α) : Int := n + 1

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none

def Lang.upTo (bits n : Int) : Option Int := if n < 0 then none else some (min bits n)

def Lang.amount (n : Int) : Option Int := if n < 0 then none else some n

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def Lang.eitherBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b - (a &&& b))
  | .negSucc a, .ofNat b => .negSucc (a - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def Lang.ascii (text : String) : List Int := text.toList.map fun c => Int.ofNat c.toNat

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.between {α : Type} (xs : List α) (a b : Int) : List α :=
  let from_end (n : Int) : Nat := (if n < 0 then n + Int.ofNat xs.length else n).toNat
  (xs.take (from_end b)).drop (from_end a)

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

def Lang.utf8 (text : List Char) : List Int :=
  text.flatMap fun c =>
    let n := c.toNat
    let last (k : Nat) : Int := Int.ofNat (128 + n / 64 ^ k % 64)
    if n < 128 then [Int.ofNat n]
    else if n < 2048 then [Int.ofNat (192 + n / 64), last 0]
    else if n < 65536 then [Int.ofNat (224 + n / 4096), last 1, last 0]
    else [Int.ofNat (240 + n / 262144), last 2, last 1, last 0]

def Lang.rune : List Int → Int × Nat
  | [] => (65533, 1)
  | a :: rest =>
    let more (k : Nat) (low high : Int) : Bool :=
      (rest.take k).length == k && (rest.take k).all (fun b => 128 ≤ b && b < 192) &&
        rest.head?.any (fun b => low ≤ b && b ≤ high)
    let next (k : Nat) : Int := (rest.take k).foldl (fun n b => n * 64 + (b - 128)) 0
    if a < 128 then (a, 1)
    else if 194 ≤ a && a < 224 && more 1 128 191 then ((a - 192) * 64 + next 1, 2)
    else if 224 ≤ a && a < 240
        && more 2 (if a = 224 then 160 else 128) (if a = 237 then 159 else 191) then
      ((a - 224) * 4096 + next 2, 3)
    else if 240 ≤ a && a < 245
        && more 3 (if a = 240 then 144 else 128) (if a = 244 then 143 else 191) then
      ((a - 240) * 262144 + next 3, 4)
    else (65533, 1)

def Lang.runesFrom : Nat → Int → List Int → List (Int × Int)
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, at_, text =>
    let (r, n) := rune text
    (at_, r) :: runesFrom fuel (at_ + Int.ofNat n) (text.drop n)

def Lang.runes (text : List Int) : List (Int × Int) := runesFrom text.length 0 text

def Lang.runeCount (text : List Int) : Int := Int.ofNat (runes text).length

def Lang.startsWith {α : Type} [BEq α] (xs part : List α) : Bool := part.isPrefixOf xs

def Lang.endsWith {α : Type} [BEq α] (xs part : List α) : Bool := part.isSuffixOf xs

def Lang.seek {α : Type} [BEq α] (part : List α) : List α → Nat → Option Nat
  | [], n => if part.isEmpty then some n else none
  | x :: xs, n => if part.isPrefixOf (x :: xs) then some n else seek part xs (n + 1)

def Lang.holds {α : Type} [BEq α] (xs part : List α) : Bool := (seek part xs 0).isSome

def Lang.placeOf {α : Type} [BEq α] (xs part : List α) : Int :=
  match seek part xs 0 with
  | some n => Int.ofNat n
  | none => -1

def Lang.placeOfItem {α : Type} [BEq α] (xs : List α) (x : α) : Int := placeOf xs [x]

def Lang.bytePlace (text part : List Char) : Option Int :=
  (seek part text 0).map fun n => Int.ofNat (size (text.take n))

def Lang.bytePlaceOf (text : List Char) (c : Char) : Option Int := bytePlace text [c]

def Lang.withoutStart {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isPrefixOf xs then some (xs.drop part.length) else none

def Lang.withoutEnd {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isSuffixOf xs then some (xs.take (xs.length - part.length)) else none

def Lang.trimStart {α : Type} [BEq α] (xs part : List α) : List α := (withoutStart xs part).getD xs

def Lang.trimEnd {α : Type} [BEq α] (xs part : List α) : List α := (withoutEnd xs part).getD xs

def Lang.startsWithItem {α : Type} [BEq α] (xs : List α) (x : α) : Bool := xs.head? == some x

def Lang.endsWithItem {α : Type} [BEq α] (xs : List α) (x : α) : Bool := xs.getLast? == some x

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def Lang.spaceOrMark (c : Char) : Bool := space c || (28 ≤ c.toNat && c.toNat ≤ 31)

def Lang.dropEnd {α : Type} (test : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile test).reverse

def Lang.trim (text : List Char) : List Char := dropEnd space (text.dropWhile space)

def Lang.trimLeft (text : List Char) : List Char := text.dropWhile space

def Lang.trimRight (text : List Char) : List Char := dropEnd space text

def Lang.strip (text : List Char) : List Char := dropEnd spaceOrMark (text.dropWhile spaceOrMark)

def Lang.lstrip (text : List Char) : List Char := text.dropWhile spaceOrMark

def Lang.rstrip (text : List Char) : List Char := dropEnd spaceOrMark text

def Lang.asciiSpace (n : Int) : Bool := [9, 10, 12, 13, 32].contains n

def Lang.digit (n : Int) : Bool := 48 ≤ n && n ≤ 57

def Lang.upper (n : Int) : Bool := 65 ≤ n && n ≤ 90

def Lang.lower (n : Int) : Bool := 97 ≤ n && n ≤ 122

def Lang.letter (n : Int) : Bool := upper n || lower n

def Lang.letterOrDigit (n : Int) : Bool := letter n || digit n

def Lang.hexDigit (n : Int) : Bool := digit n || (65 ≤ n && n ≤ 70) || (97 ≤ n && n ≤ 102)

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def Lang.glyph (n : Int) (bytes : List Int) : Option Char :=
  let c := Char.ofNat n.toNat
  if utf8 [c] = bytes then some c else none

def Lang.glyphs : List Int → Option (List Char)
  | [] => some []
  | a :: rest =>
    if a < 128 then do return (← glyph a [a]) :: (← glyphs rest)
    else match rest with
    | [] => none
    | b :: rest =>
      if a < 224 then do return (← glyph ((a - 192) * 64 + (b - 128)) [a, b]) :: (← glyphs rest)
      else match rest with
      | [] => none
      | c :: rest =>
        let three := ((a - 224) * 64 + (b - 128)) * 64 + (c - 128)
        if a < 240 then do return (← glyph three [a, b, c]) :: (← glyphs rest)
        else match rest with
        | [] => none
        | d :: rest => do
          let four := (((a - 240) * 64 + (b - 128)) * 64 + (c - 128)) * 64 + (d - 128)
          return (← glyph four [a, b, c, d]) :: (← glyphs rest)

def Lang.width (c : Char) : Int := Int.ofNat c.utf8Size

def Lang.toLower (c : Char) : Char := if upper (code c) then Char.ofNat (c.toNat + 32) else c

def Lang.toUpper (c : Char) : Char := if lower (code c) then Char.ofNat (c.toNat - 32) else c

def Lang.allLower (text : List Char) : List Char := text.map toLower

def Lang.allUpper (text : List Char) : List Char := text.map toUpper

def Lang.onlyCode : List Char → Option Int
  | [c] => some (code c)
  | _ => none

def Lang.decimal (n : Int) : List Char := (toString n).toList

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.bad {α ε : Type} : Result α ε → Option ε
  | .ok _ => none
  | .error x => some x

def Lang.isGood {α ε : Type} (r : Result α ε) : Bool := (good r).isSome

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def Lang.goodOr {α ε : Type} (r : Result α ε) (x : α) : α := (good r).getD x

def Lang.orBad {α ε : Type} (x : Option α) (e : ε) : Result α ε :=
  match x with
  | some x => .ok x
  | none => .error e

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def Lang.mappedOrStop {α β : Type} (x : Option α) (f : α → Option β) : Option (Option β) :=
  match x with
  | some x => (f x).map some
  | none => some none

def Lang.chained {α β : Type} (x : Option α) (f : α → Option β) : Option β := x.bind f

def Lang.chainedOrStop {α β : Type} (x : Option α) (f : α → Option (Option β)) :
    Option (Option β) :=
  match x with
  | some x => f x
  | none => some none

def Lang.passed {α : Type} (x : Option α) (f : α → Bool) : Option α := x.filter f

def Lang.passedOrStop {α : Type} (x : Option α) (f : α → Option Bool) : Option (Option α) :=
  match x with
  | some x => (f x).map fun held => if held then some x else none
  | none => some none

def Lang.anyHeld {α : Type} (x : Option α) (f : α → Bool) : Bool := x.any f

def Lang.anyHeldOrStop {α : Type} (x : Option α) (f : α → Option Bool) : Option (Bool) :=
  match x with
  | some x => f x
  | none => some false

def Lang.eachHeld {α : Type} (x : Option α) (f : α → Bool) : Bool := x.all f

def Lang.eachHeldOrStop {α : Type} (x : Option α) (f : α → Option Bool) : Option (Bool) :=
  match x with
  | some x => f x
  | none => some true

def Lang.mappedOr {α β : Type} (x : Option α) (y : β) (f : α → β) : β := (x.map f).getD y

def Lang.mappedOrOrStop {α β : Type} (x : Option α) (y : β) (f : α → Option β) : Option (β) :=
  match x with
  | some x => f x
  | none => some y

def Lang.mappedElse {α β : Type} (x : Option α) (g : Unit → β) (f : α → β) : β :=
  match x with
  | some x => f x
  | none => g ()

def Lang.mappedElseOrStop {α β : Type} (x : Option α) (g : Unit → Option β) (f : α → Option β) :
    Option β :=
  match x with
  | some x => f x
  | none => g ()

def Lang.heldElse {α : Type} (x : Option α) (f : Unit → α) : α := x.getD (f ())

def Lang.heldElseOrStop {α : Type} (x : Option α) (f : Unit → Option α) : Option (α) := match x with
  | some x => some x
  | none => f ()

def Lang.orElse {α : Type} (x : Option α) (f : Unit → Option α) : Option α := x.or (f ())

def Lang.orElseOrStop {α : Type} (x : Option α) (f : Unit → Option (Option α)) :
    Option (Option α) :=
  match x with
  | some x => some (some x)
  | none => f ()

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.thoseOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option (List α) :=
  xs.filterM f

def Lang.eachHeldOf {α β : Type} (xs : List α) (f : α → Option β) : List β := xs.filterMap f

def Lang.eachHeldOfOrStop {α β : Type} (xs : List α) (f : α → Option (Option β)) :
    Option (List β) :=
  (xs.mapM f).map (·.filterMap id)

def Lang.eachOf {α β : Type} (xs : List α) (f : α → List β) : List β := xs.flatMap f

def Lang.eachOfOrStop {α β : Type} (xs : List α) (f : α → Option (List β)) : Option (List β) :=
  (xs.mapM f).map List.flatten

def Lang.firstHeld {α β : Type} (xs : List α) (f : α → Option β) : Option β := xs.findSome? f

def Lang.firstHeldOrStop {α β : Type} : List α → (α → Option (Option β)) → Option (Option β)
  | [], _ => some none
  | x :: xs, f => do
    match ← f x with
    | some y => some (some y)
    | none => firstHeldOrStop xs f

def Lang.firstOf {α : Type} (xs : List α) (f : α → Bool) : Option α := xs.find? f

def Lang.firstOfOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option (Option α) :=
  firstHeldOrStop xs fun x => (f x).map fun held => if held then some x else none

def Lang.placeWhere {α : Type} (xs : List α) (f : α → Bool) : Option Int :=
  (xs.findIdx? f).map Int.ofNat

def Lang.placeWhereOrStop {α : Type} (xs : List α) (f : α → Option Bool) :
    Option (Option Int) :=
  firstHeldOrStop xs.zipIdx fun (x, i) =>
    (f x).map fun held => if held then some (Int.ofNat i) else none

def Lang.anyOf {α : Type} (xs : List α) (f : α → Bool) : Bool := xs.any f

def Lang.anyOfOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option Bool :=
  (firstOfOrStop xs f).map Option.isSome

def Lang.allOf {α : Type} (xs : List α) (f : α → Bool) : Bool := xs.all f

def Lang.allOfOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option Bool :=
  (firstOfOrStop xs fun x => (f x).map (!·)).map Option.isNone

def Lang.fold {α β : Type} (xs : List α) (y : β) (f : β → α → β) : β := xs.foldl f y

def Lang.foldOrStop {α β : Type} (xs : List α) (y : β) (f : β → α → Option β) : Option β :=
  xs.foldlM f y

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def Lang.flat {α : Type} (xs : List (List α)) : List α := xs.flatten

def Lang.heldOnly {α : Type} (xs : List (Option α)) : List α := xs.filterMap id

def Lang.skip {α : Type} (xs : List α) (n : Int) : List α := xs.drop n.toNat

def Lang.take {α : Type} (xs : List α) (n : Int) : List α := xs.take n.toNat

def Lang.yesOrNo (b : Bool) : List Char := (if b then "true" else "false").toList

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.splitAtChar (text : List Char) (c : Char) : List (List Char) := splitAt text [c]

def Lang.splitWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  text.foldr (init := [[]]) fun c parts =>
    if f c then [] :: parts else (c :: parts.headD []) :: parts.tail

def Lang.splitOnce (text part : List Char) : Option (List Char × List Char) :=
  (seek part text 0).map fun n => (text.take n, text.drop (n + part.length))

def Lang.splitOnceAt (text : List Char) (c : Char) : Option (List Char × List Char) :=
  splitOnce text [c]

def Lang.splitLast (text part : List Char) : Option (List Char × List Char) :=
  (splitOnce text.reverse part.reverse).map fun (b, a) => (a.reverse, b.reverse)

def Lang.splitLastAt (text : List Char) (c : Char) : Option (List Char × List Char) :=
  splitLast text [c]

def Lang.lines (text : List Char) : List (List Char) :=
  let parts := splitAt text ['\n']
  let whole := parts.dropLast.map fun line => (withoutEnd line ['\r']).getD line
  whole ++ parts.getLast?.toList.filter (!·.isEmpty)

def Lang.fields (text : List Char) : List (List Char) :=
  (splitWhere text space).filter (!·.isEmpty)

def Lang.placed (text : List Char) : List (Int × Char) :=
  text.zipIdx.map fun (c, i) => (Int.ofNat (size (text.take i)), c)

def Lang.dropStartsFrom (part : List Char) : Nat → List Char → List Char
  | 0, text => text
  | fuel + 1, text =>
    match withoutStart text part with
    | some rest => dropStartsFrom part fuel rest
    | none => text

def Lang.dropStarts (text part : List Char) : List Char := dropStartsFrom part text.length text

def Lang.dropStartChars (text : List Char) (c : Char) : List Char := dropStarts text [c]

def Lang.dropEnds (text part : List Char) : List Char :=
  (dropStarts text.reverse part.reverse).reverse

def Lang.dropEndChars (text : List Char) (c : Char) : List Char := dropEnds text [c]

def Lang.dropAround (text : List Char) (c : Char) : List Char :=
  dropEndChars (dropStartChars text c) c

def Lang.joined (texts : List (List Char)) (part : List Char) : List Char :=
  part.intercalate texts

def Lang.replaced (text part other : List Char) : List Char := joined (splitAt text part) other

def Lang.replacedChar (text : List Char) (c : Char) (other : List Char) : List Char :=
  replaced text [c] other

def Lang.placeOfChar (text : List Char) (f : Char → Bool) : Option Int :=
  (text.findIdx? f).map fun n => Int.ofNat (size (text.take n))

def Lang.startsWhere (text : List Char) (f : Char → Bool) : Bool := text.head?.any f

def Lang.withoutStartChar (text : List Char) (c : Char) : Option (List Char) :=
  withoutStart text [c]

def Lang.withoutEndChar (text : List Char) (c : Char) : Option (List Char) :=
  withoutEnd text [c]

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def Lang.nothing {α : Type} (_ : List α) : List α := []

def Lang.nothingHeld {α : Type} (_ : Option α) : Option α := none

def Lang.without {α : Type} (xs : List α) (i : Int) : List α := xs.eraseIdx i.toNat

def Lang.inserted {α : Type} (xs : List α) (i : Int) (x : α) : Option (List α) :=
  if 0 ≤ i ∧ i ≤ Int.ofNat xs.length then some (xs.take i.toNat ++ x :: xs.drop i.toNat)
  else none

def Lang.swapped {α : Type} (xs : List α) (i j : Int) : Option (List α) := do
  let x ← item xs i
  let y ← item xs j
  some ((xs.set i.toNat y).set j.toNat x)

def Lang.putBack {α : Type} (xs : List α) (at' : Int) (ys : List α) : List α :=
  xs.take at'.toNat ++ ys ++ xs.drop (at'.toNat + ys.length)

def Lang.sameLength {α : Type} (xs ys : List α) : Option (List α) :=
  if xs.length = ys.length then some ys else none

def Lang.filledWith {α : Type} (xs : List α) (x : α) : List α := xs.map fun _ => x

def Lang.sorted (xs : List Int) : List Int := xs.mergeSort

def Lang.withoutRepeats {α : Type} [BEq α] : List α → List α
  | x :: y :: rest =>
    if x == y then withoutRepeats (x :: rest) else x :: withoutRepeats (y :: rest)
  | xs => xs

def Lang.thenHeld {α : Type} (b : Bool) (x : α) : Option α := if b then some x else none

def Lang.thenRun {α : Type} (b : Bool) (f : Unit → α) : Option α := if b then some (f ()) else none

def Lang.thenRunOrStop {α : Type} (b : Bool) (f : Unit → Option α) : Option (Option α) :=
  if b then (f ()).map some else some none

def Lang.orEmpty {α : Type} (x : Option (List α)) : List α := x.getD []

def Lang.orFalse (x : Option Bool) : Bool := x.getD false

def Lang.orZero (x : Option Int) : Int := x.getD 0

def Lang.dropStartsWhere (s : List Char) (f : Char → Bool) : List Char := s.dropWhile f

def Lang.dropEndsWhere (s : List Char) (f : Char → Bool) : List Char :=
  (s.reverse.dropWhile f).reverse

def Lang.dropAroundWhere (s : List Char) (f : Char → Bool) : List Char :=
  ((s.dropWhile f).reverse.dropWhile f).reverse

def Lang.dropStartsWhereOrStop : List Char → (Char → Option Bool) → Option (List Char)
  | [], _ => some []
  | c :: rest, f => do if ← f c then dropStartsWhereOrStop rest f else some (c :: rest)

def Lang.dropEndsWhereOrStop (s : List Char) (f : Char → Option Bool) : Option (List Char) :=
  (dropStartsWhereOrStop s.reverse f).map List.reverse

def Lang.dropAroundWhereOrStop (s : List Char) (f : Char → Option Bool) : Option (List Char) := do
  dropEndsWhereOrStop (← dropStartsWhereOrStop s f) f

def Lang.digitsOf (s : List Char) : Option Int :=
  if s.isEmpty || s.any (fun c => c < '0' || '9' < c) then none
  else some (Int.ofNat (s.foldl (fun n c => n * 10 + (c.toNat - 48)) 0))

def Lang.parsed (low high : Int) (s : List Char) : Lang.Result Int Unit :=
  let read := match s with
    | '+' :: rest => digitsOf rest
    | '-' :: rest => if low < 0 then (digitsOf rest).map (fun n => -n) else none
    | _ => digitsOf s
  match read with
  | some n => if low ≤ n ∧ n ≤ high then .ok n else .error ()
  | none => .error ()

def Lang.fromUtf8 (bytes : List Int) : Lang.Result (List Char) Unit :=
  match glyphs bytes with
  | some text => .ok text
  | none => .error ()

def Lang.sized {α : Type} (size : Nat) (xs : List α) : Lang.Result (List α) Unit :=
  if xs.length = size then .ok xs else .error ()

def Lang.bytesOf (size : Nat) (n : Int) : List Int :=
  (List.range size).reverse.map fun at' => (n / 256 ^ at') % 256

def Lang.ofBytes (xs : List Int) : Int := xs.foldl (fun n x => n * 256 + x) 0

def Lang.fitting (low high n : Int) : Lang.Result Int Unit :=
  if low ≤ n ∧ n ≤ high then .ok n else .error ()

def Lang.pushed (text : List Char) (c : Char) : List Char := text ++ [c]

def Lang.repeated {α : Type} (xs : List α) (n : Int) : List α :=
  (List.replicate n.toNat xs).flatten

def Lang.cutAt (text : List Char) (n : Int) : Option (List Char × List Char) := do
  let rest ← afterBytes text n
  some (text.take (text.length - rest.length), rest)

def Lang.splitList {α : Type} (xs : List α) (n : Int) : Option (List α × List α) :=
  if 0 ≤ n ∧ n ≤ Int.ofNat xs.length then some (xs.take n.toNat, xs.drop n.toNat) else none

def Lang.firstAndRest {α : Type} : List α → Option (α × List α)
  | [] => none
  | x :: rest => some (x, rest)

def Lang.lastAndRest {α : Type} (xs : List α) : Option (α × List α) :=
  xs.getLast?.map fun x => (x, xs.dropLast)

def Lang.splitBackAt (text : List Char) (c : Char) : List (List Char) := (splitAt text [c]).reverse

def Lang.placeOfCharOrStop (text : List Char) (f : Char → Option Bool) : Option (Option Int) := do
  let mut before : Nat := 0
  for c in text do
    if ← f c then return some (Int.ofNat before)
    before := before + c.utf8Size
  return none

def Lang.startsWhereOrStop (text : List Char) (f : Char → Option Bool) : Option Bool :=
  match text with
  | [] => some false
  | c :: _ => f c

def Lang.withHeld {α : Type} (xs : List α) (x : Option α) : List α := xs ++ x.toList

def Lang.precedes {α : Type} (less : α → α → Bool) : List α → List α → Bool
  | _, [] => false
  | [], _ => true
  | x :: xs, y :: ys => less x y || (!less y x && Lang.precedes less xs ys)

def Lang.inOrder {α : Type} [Ord α] (xs : List α) : Bool :=
  (xs.zip (xs.drop 1)).all fun (x, y) => compare x y == .lt

def Lang.withItem {α : Type} [Ord α] : List α → α → List α
  | [], x => [x]
  | y :: rest, x => match compare x y with
    | .lt => x :: y :: rest
    | .eq => y :: rest
    | .gt => y :: withItem rest x

def Lang.withItems {α : Type} [Ord α] (xs ys : List α) : List α := ys.foldl withItem xs

def Lang.setOf {α : Type} [Ord α] (xs : List α) : List α := withItems [] xs

def Lang.lacksItem {α : Type} [BEq α] (xs : List α) (x : α) : Bool := !xs.contains x

def Lang.withoutItem {α : Type} [BEq α] (xs : List α) (x : α) : List α :=
  xs.filter fun y => !(y == x)

def Lang.united {α : Type} [Ord α] (xs ys : List α) : List α := withItems xs ys

def Lang.inBoth {α : Type} [BEq α] (xs ys : List α) : List α := xs.filter ys.contains

def Lang.onlyFirst {α : Type} [BEq α] (xs ys : List α) : List α := xs.filter fun x => !ys.contains x

def Lang.subset {α : Type} [BEq α] (xs ys : List α) : Bool := xs.all ys.contains

def Lang.superset {α : Type} [BEq α] (xs ys : List α) : Bool := ys.all xs.contains

def Lang.disjoint {α : Type} [BEq α] (xs ys : List α) : Bool := !xs.any ys.contains

def Lang.withEntry {κ ν : Type} [Ord κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (l, w) :: rest, k, v => match compare k l with
    | .lt => (k, v) :: (l, w) :: rest
    | .eq => (l, v) :: rest
    | .gt => (l, w) :: withEntry rest k v

def Lang.withEntries {κ ν : Type} [Ord κ] (xs ys : List (κ × ν)) : List (κ × ν) :=
  ys.foldl (fun held (k, v) => withEntry held k v) xs

def Lang.mapOf {κ ν : Type} [Ord κ] (xs : List (κ × ν)) : List (κ × ν) :=
  xs.foldl (fun held (k, v) => withEntry held k v) []

def Lang.entriesWithin {κ α : Type} [Ord κ] (key : α → κ) (xs : List α) (low high : Option κ)
    (last : Bool) : Option (List α) :=
  let isAfter (a b : κ) : Bool := compare a b == .gt
  if low.any fun a => high.any (isAfter a) then none
  else some (xs.filter fun x =>
    low.all (fun a => !isAfter a (key x)) &&
      high.all (fun b => compare (key x) b == .lt || (last && compare (key x) b == .eq)))

def Lang.lookup {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : Option ν := xs.lookup k

def Lang.lookupFor {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) (_ : ν) : Option ν :=
  xs.lookup k

def Lang.withoutEntry {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : List (κ × ν) :=
  xs.filter fun (l, _) => !(l == k)

def Lang.hasKey {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : Bool :=
  xs.any fun (l, _) => l == k

def Lang.heldKeys {κ ν : Type} (xs : List (κ × ν)) : List κ := xs.map (·.1)

def Lang.heldValues {κ ν : Type} (xs : List (κ × ν)) : List ν := xs.map (·.2)

def Lang.power (a b : Int) : Option Int :=
  if b < 0 then none
  else if a = 0 ∨ a = 1 then some (if b = 0 then 1 else a)
  else if a = -1 then some (if b % 2 = 0 then 1 else -1)
  else if b > 128 then none
  else some (a ^ b.toNat)

def Lang.absDiff (a b : Int) : Int := Int.ofNat (a - b).natAbs

def Lang.oneCount (n : Int) : Int :=
  Int.ofNat ((Nat.toDigits 2 n.toNat).countP (· == '1'))

def Lang.padded (fill : Char) (side wide : Nat) (text : List Char) : List Char :=
  let room := wide - text.length
  let left := if side = 0 then 0 else if side = 1 then room else room / 2
  List.replicate left fill ++ text ++ List.replicate (room - left) fill

def Lang.zeroPadded (wide : Nat) (text : List Char) : List Char := match text with
  | '-' :: rest => '-' :: padded '0' 1 (wide - 1) rest
  | text => padded '0' 1 wide text

def Lang.inBase (base : Nat) (upper : Bool) (n : Int) : List Char :=
  let digits := Nat.toDigits base n.toNat
  if upper then digits.map Char.toUpper else digits

def Lang.isAscii (c : Int) : Bool := decide (c < 128)

def Lang.zerosBefore8 (n : Int) : Int :=
  if n = 0 then 8 else 7 - Int.ofNat (Nat.log2 n.toNat)

def Lang.zerosAfter8 (n : Int) : Int :=
  if n = 0 then 8 else Int.ofNat (Nat.log2 (Nat.gcd n.toNat (2 ^ 8)))

def Lang.zerosBefore16 (n : Int) : Int :=
  if n = 0 then 16 else 15 - Int.ofNat (Nat.log2 n.toNat)

def Lang.zerosAfter16 (n : Int) : Int :=
  if n = 0 then 16 else Int.ofNat (Nat.log2 (Nat.gcd n.toNat (2 ^ 16)))

def Lang.zerosBefore32 (n : Int) : Int :=
  if n = 0 then 32 else 31 - Int.ofNat (Nat.log2 n.toNat)

def Lang.zerosAfter32 (n : Int) : Int :=
  if n = 0 then 32 else Int.ofNat (Nat.log2 (Nat.gcd n.toNat (2 ^ 32)))

def Lang.zerosBefore64 (n : Int) : Int :=
  if n = 0 then 64 else 63 - Int.ofNat (Nat.log2 n.toNat)

def Lang.zerosAfter64 (n : Int) : Int :=
  if n = 0 then 64 else Int.ofNat (Nat.log2 (Nat.gcd n.toNat (2 ^ 64)))

def Lang.zerosBefore128 (n : Int) : Int :=
  if n = 0 then 128 else 127 - Int.ofNat (Nat.log2 n.toNat)

def Lang.zerosAfter128 (n : Int) : Int :=
  if n = 0 then 128 else Int.ofNat (Nat.log2 (Nat.gcd n.toNat (2 ^ 128)))

def Lang.chunksFrom {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, xs => xs.take n :: chunksFrom n fuel (xs.drop n)

def Lang.chunks {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  if n ≤ 0 then none else some (chunksFrom n.toNat xs.length xs)

def Lang.wholeChunks {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  if n ≤ 0 then none
  else some ((chunksFrom n.toNat xs.length xs).filter fun part => part.length == n.toNat)

def Lang.pieces {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  if n ≤ 0 then none
  else some ((List.range (xs.length + 1 - n.toNat)).map fun i => (xs.drop i).take n.toNat)

def Lang.halvedOrStop {α : Type} (above : α → Option Bool) (xs : List α) :
    Nat → Nat → Nat → Option Nat
  | 0, base, _ => some base
  | fuel + 1, base, size =>
    if size ≤ 1 then some base
    else match xs[base + size / 2]? with
      | none => none
      | some x => match above x with
        | none => none
        | some true => halvedOrStop above xs fuel base (size - size / 2)
        | some false => halvedOrStop above xs fuel (base + size / 2) (size - size / 2)

def Lang.searchedOrStop {α β : Type} (xs : List α) (less more : β → Bool)
    (f : α → Option β) : Option (Lang.Result Int Int) :=
  if xs.isEmpty then some (.error 0)
  else match halvedOrStop (fun x => (f x).map more) xs xs.length 0 xs.length with
    | none => none
    | some base => match xs[base]? with
      | none => none
      | some x => (f x).map fun order =>
        if less order then .error (Int.ofNat (base + 1))
        else if more order then .error (Int.ofNat base)
        else .ok (Int.ofNat base)

def Lang.searched {α β : Type} (xs : List α) (less more : β → Bool) (f : α → β) :
    Lang.Result Int Int :=
  (searchedOrStop xs less more fun x => some (f x)).getD (.error 0)

def Lang.highest (xs : List Int) : Option Int := xs.foldl (fun held x => match held with
  | some y => some (max y x)
  | none => some x) none

def Lang.lowest (xs : List Int) : Option Int := xs.foldl (fun held x => match held with
  | some y => some (min y x)
  | none => some x) none

def Lang.lesser (a b : Int) : Int := min a b

def Lang.greater (a b : Int) : Int := max a b

def Lang.divided {α : Type} (xs : List α) (f : α → Bool) : List α × List α := xs.partition f

def Lang.everyNth {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ 0 then none
  else some ((xs.zipIdx.filter fun (_, i) => i % n.toNat == 0).map (·.1))

def Lang.sortedBy {α : Type} (xs : List α) (f : α → Int) : List α :=
  xs.mergeSort fun a b => decide (f a ≤ f b)

def Lang.sortedUp {α : Type} [Ord α] (xs : List α) : List α :=
  xs.mergeSort fun a b => (compare a b).isLE

def Lang.sortedUpBy {α κ : Type} [Ord κ] (xs : List α) (f : α → κ) : List α :=
  xs.mergeSort fun a b => (compare (f a) (f b)).isLE

def Lang.sortedUpByOrStop {α κ : Type} [Ord κ] (xs : List α) (f : α → Option κ) :
    Option (List α) :=
  if xs.length < 2 then some xs
  else (xs.mapM f).map fun keys =>
    ((keys.zip xs).mergeSort fun a b => (compare a.1 b.1).isLE).map (·.2)

def Lang.highestUp {α : Type} [Ord α] (xs : List α) : Option α :=
  xs.foldl (fun held x => match held with
    | some y => some (if (compare y x).isGT then y else x)
    | none => some x) none

def Lang.lowestUp {α : Type} [Ord α] (xs : List α) : Option α :=
  xs.foldl (fun held x => match held with
    | some y => some (if (compare y x).isGT then x else y)
    | none => some x) none

def Lang.highestUpBy {α κ : Type} [Ord κ] (xs : List α) (f : α → κ) : Option α :=
  xs.foldl (fun held x => match held with
    | some y => some (if (compare (f y) (f x)).isGT then y else x)
    | none => some x) none

def Lang.lowestUpBy {α κ : Type} [Ord κ] (xs : List α) (f : α → κ) : Option α :=
  xs.foldl (fun held x => match held with
    | some y => some (if (compare (f y) (f x)).isGT then x else y)
    | none => some x) none

def Lang.filledOr {α : Type} (x : Option α) (y : α) : Option α := some (x.getD y)

def Lang.emptyFor {α : Type} (_ : Int) : List α := []

def Lang.roomFor {α : Type} (xs : List α) (_ : Int) : List α := xs

def Lang.resized {α : Type} (xs : List α) (n : Int) (x : α) : List α :=
  xs.take n.toNat ++ List.replicate (n.toNat - xs.length) x

def Lang.repeatedText (text : List Char) (n : Int) : Option (List Char) :=
  if Int.ofNat (Lang.size text) * n ≤ 9223372036854775807 then
    some (if text.isEmpty then [] else (List.replicate n.toNat text).flatten)
  else none

def Lang.endsWhere (text : List Char) (f : Char → Bool) : Bool := text.getLast?.any f

def Lang.withoutStartWhere (text : List Char) (f : Char → Bool) : Option (List Char) :=
  if startsWhere text f then some (text.drop 1) else none

def Lang.withoutEndWhere (text : List Char) (f : Char → Bool) : Option (List Char) :=
  if endsWhere text f then some text.dropLast else none

def Lang.splitOnceWhere (text : List Char) (f : Char → Bool) : Option (List Char × List Char) :=
  (text.findIdx? f).map fun n => (text.take n, text.drop (n + 1))

def Lang.splitLastWhere (text : List Char) (f : Char → Bool) : Option (List Char × List Char) :=
  (splitOnceWhere text.reverse f).map fun (b, a) => (a.reverse, b.reverse)

def Lang.replacedWhere (text : List Char) (f : Char → Bool) (other : List Char) : List Char :=
  joined (splitWhere text f) other

def Lang.lastPlace (text part : List Char) : Option Int :=
  (splitLast text part).map fun (before, _) => Int.ofNat (size before)

def Lang.lastPlaceWhere (text : List Char) (f : Char → Bool) : Option Int :=
  (splitLastWhere text f).map fun (before, _) => Int.ofNat (size before)

def Lang.matchPlaces (text part : List Char) : List (Int × List Char) :=
  ((splitAt text part).dropLast.foldl (init := ([], 0)) fun (found, passed) piece =>
    let here := passed + size piece
    (found ++ [(Int.ofNat here, part)], here + size part)).1

def Lang.matchPlacesWhere (text : List Char) (f : Char → Bool) : List (Int × List Char) :=
  (placed text).filterMap fun (n, c) => if f c then some (n, [c]) else none

def Lang.matchesOf (text part : List Char) : List (List Char) :=
  (matchPlaces text part).map (·.2)

def Lang.matchesWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  (text.filter f).map ([·])

def Lang.splitAfter (text part : List Char) : List (List Char) :=
  let parts := splitAt text part
  parts.dropLast.map (· ++ part) ++ parts.getLast?.toList.filter (!·.isEmpty)

def Lang.splitAfterWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  text.foldr (init := []) fun c parts =>
    if f c then [c] :: parts else
      match parts with
      | [] => [[c]]
      | part :: parts => (c :: part) :: parts

def Lang.splitUpTo (text : List Char) (n : Int) (part : List Char) : List (List Char) :=
  let parts := splitAt text part
  if n ≤ 0 then [] else if Int.ofNat parts.length ≤ n then parts else
    parts.take (n.toNat - 1) ++ [joined (parts.drop (n.toNat - 1)) part]

def Lang.splitUpToFrom (f : Char → Bool) : Nat → List Char → Int → List (List Char)
  | 0, text, _ => [text]
  | fuel + 1, text, n =>
    if n ≤ 1 then [text] else
      match splitOnceWhere text f with
      | some (first, rest) => first :: splitUpToFrom f fuel rest (n - 1)
      | none => [text]

def Lang.splitUpToWhere (text : List Char) (n : Int) (f : Char → Bool) : List (List Char) :=
  if n ≤ 0 then [] else splitUpToFrom f text.length text n

def Lang.splitBack (text part : List Char) : List (List Char) :=
  (splitAt text.reverse part.reverse).map List.reverse

def Lang.splitBackWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  (splitWhere text f).reverse

def Lang.splitBackUpTo (text : List Char) (n : Int) (part : List Char) : List (List Char) :=
  (splitUpTo text.reverse n part.reverse).map List.reverse

def Lang.splitBackUpToWhere (text : List Char) (n : Int) (f : Char → Bool) : List (List Char) :=
  (splitUpToWhere text.reverse n f).map List.reverse

def Lang.withTexts (text : List Char) (more : List (List Char)) : List Char := text ++ more.flatten

def Lang.after {α β γ : Type} (f : α → Option (Option β)) (g : β → Option (Option γ)) (x : α) :
    Option (Option γ) := do
  match ← f x with
  | some y => g y
  | none => some none

def Lang.allHeld {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (allHeld xs).map (x :: ·)

def Lang.allGood {α ε : Type} : List (Result α ε) → Result (List α) ε
  | [] => .ok []
  | .error e :: _ => .error e
  | .ok x :: xs => match allGood xs with
    | .ok ys => .ok (x :: ys)
    | .error e => .error e

def Lang.unlessBad {α ε : Type} (bad : Option ε) (x : α) : Result α ε :=
  match bad with
  | some e => .error e
  | none => .ok x

def Lang.andHeld {α β : Type} (x : Option α) (y : Option β) : Option β := x.bind fun _ => y

def Lang.oneHeld {α : Type} : Option α → Option α → Option α
  | some x, none => some x
  | none, some y => some y
  | _, _ => none

def Lang.bothHeld {α β : Type} : Option α → Option β → Option (α × β)
  | some x, some y => some (x, y)
  | _, _ => none

def Lang.turnedOut {α ε : Type} : Option (Result α ε) → Result (Option α) ε
  | none => .ok none
  | some (.ok x) => .ok (some x)
  | some (.error e) => .error e

def Lang.turnedIn {α ε : Type} : Result (Option α) ε → Option (Result α ε)
  | .ok none => none
  | .ok (some x) => some (.ok x)
  | .error e => some (.error e)

def Lang.orBadElse {α ε : Type} (x : Option α) (f : Unit → ε) : Result α ε :=
  match x with
  | some x => .ok x
  | none => .error (f ())

def Lang.orBadElseOrStop {α ε : Type} (x : Option α) (f : Unit → Option ε) :
    Option (Result α ε) :=
  match x with
  | some x => some (.ok x)
  | none => (f ()).map .error

def Lang.mappedGood {α β ε : Type} (r : Result α ε) (f : α → β) : Result β ε :=
  match r with
  | .ok x => .ok (f x)
  | .error e => .error e

def Lang.mappedGoodOrStop {α β ε : Type} (r : Result α ε) (f : α → Option β) :
    Option (Result β ε) :=
  match r with
  | .ok x => (f x).map .ok
  | .error e => some (.error e)

def Lang.mappedBad {α δ ε : Type} (r : Result α ε) (f : ε → δ) : Result α δ :=
  match r with
  | .ok x => .ok x
  | .error e => .error (f e)

def Lang.mappedBadOrStop {α δ ε : Type} (r : Result α ε) (f : ε → Option δ) :
    Option (Result α δ) :=
  match r with
  | .ok x => some (.ok x)
  | .error e => (f e).map .error

def Lang.chainedGood {α β ε : Type} (r : Result α ε) (f : α → Result β ε) : Result β ε :=
  match r with
  | .ok x => f x
  | .error e => .error e

def Lang.chainedGoodOrStop {α β ε : Type} (r : Result α ε) (f : α → Option (Result β ε)) :
    Option (Result β ε) :=
  match r with
  | .ok x => f x
  | .error e => some (.error e)

def Lang.chainedBad {α δ ε : Type} (r : Result α ε) (f : ε → Result α δ) : Result α δ :=
  match r with
  | .ok x => .ok x
  | .error e => f e

def Lang.chainedBadOrStop {α δ ε : Type} (r : Result α ε) (f : ε → Option (Result α δ)) :
    Option (Result α δ) :=
  match r with
  | .ok x => some (.ok x)
  | .error e => f e

def Lang.goodMappedElse {α β ε : Type} (r : Result α ε) (g : ε → β) (f : α → β) : β :=
  match r with
  | .ok x => f x
  | .error e => g e

def Lang.goodMappedElseOrStop {α β ε : Type} (r : Result α ε) (g : ε → Option β)
    (f : α → Option β) : Option (β) :=
  match r with
  | .ok x => f x
  | .error e => g e

def Lang.goodElse {α ε : Type} (r : Result α ε) (f : ε → α) : α := goodMappedElse r f id

def Lang.goodElseOrStop {α ε : Type} (r : Result α ε) (f : ε → Option α) : Option (α) :=
  goodMappedElseOrStop r f some

def Lang.goodMappedOr {α β ε : Type} (r : Result α ε) (y : β) (f : α → β) : β :=
  goodMappedElse r (fun _ => y) f

def Lang.goodMappedOrOrStop {α β ε : Type} (r : Result α ε) (y : β) (f : α → Option β) :
    Option (β) :=
  goodMappedElseOrStop r (fun _ => some y) f

def Lang.anyGood {α ε : Type} (r : Result α ε) (f : α → Bool) : Bool :=
  goodMappedElse r (fun _ => false) f

def Lang.anyGoodOrStop {α ε : Type} (r : Result α ε) (f : α → Option Bool) : Option (Bool) :=
  goodMappedElseOrStop r (fun _ => some false) f

def Lang.anyBad {α ε : Type} (r : Result α ε) (f : ε → Bool) : Bool :=
  goodMappedElse r f fun _ => false

def Lang.anyBadOrStop {α ε : Type} (r : Result α ε) (f : ε → Option Bool) : Option (Bool) :=
  goodMappedElseOrStop r f fun _ => some false

def Lang.andGood {α β ε : Type} (r : Result α ε) (s : Result β ε) : Result β ε :=
  chainedGood r fun _ => s

def Lang.orGood {α δ ε : Type} (r : Result α ε) (s : Result α δ) : Result α δ :=
  chainedBad r fun _ => s

def Lang.wroteAll : List (Unit → Option (Result Unit Unit × List Char)) →
    Option (Result Unit Unit × List Char)
  | [] => some (.ok (), [])
  | f :: fs => do
    let one ← f ()
    if isBad one.1 then
      return one
    let rest ← wroteAll fs
    return (rest.1, one.2 ++ rest.2)

def Lang.fullyWritten (held : Result Unit Unit × List Char) : Option (List Char) :=
  if isGood held.1 then some held.2 else none

def Lang.digitOf (n base : Int) : Option (Option Char) :=
  if base > 36 then none
  else some (if n < base then some (Char.ofNat (if n < 10 then n.toNat + 48 else n.toNat + 87))
    else none)

def Lang.charOf (n : Int) : Option Char :=
  if n < 55296 ∨ 57343 < n ∧ n < 1114112 then some (Char.ofNat n.toNat) else none

def Lang.charAt (n : Int) : Char := Char.ofNat n.toNat

def Lang.digitIn (c base : Int) : Option (Option Int) :=
  if base < 2 ∨ base > 36 then none
  else
    let n := if 48 ≤ c ∧ c ≤ 57 then c - 48 else if 97 ≤ c ∧ c ≤ 122 then c - 87
      else if 65 ≤ c ∧ c ≤ 90 then c - 55 else 99
    some (if n < base then some n else none)

def Lang.parsedIn (low high base : Int) (s : List Char) : Lang.Result Int Unit :=
  let (sign, rest) := match s with
    | '+' :: rest => (1, rest)
    | '-' :: rest => if low < 0 then (-1, rest) else (1, s)
    | _ => ((1 : Int), s)
  match rest.mapM (fun c => (digitIn (code c) base).join) with
  | some (d :: ds) =>
    let n := sign * (d :: ds).foldl (fun n d => n * base + d) 0
    if low ≤ n ∧ n ≤ high then .ok n else .error ()
  | _ => .error ()

def Lang.isDigitIn (c base : Int) : Option Bool := (digitIn c base).map Option.isSome

def Lang.sameLetter (a b : Char) : Bool := toLower a == toLower b

def Lang.sameByte (a b : Int) : Bool :=
  let low := fun (n : Int) => if 65 ≤ n ∧ n ≤ 90 then n + 32 else n
  low a == low b

def Lang.sameLetters (a b : List Char) : Bool := allLower a == allLower b

def Lang.isBoundary (text : List Char) (n : Int) : Bool :=
  (List.range (text.length + 1)).any fun k => Int.ofNat (size (text.take k)) == n

def Lang.splitEnded (text part : List Char) : List (List Char) :=
  let parts := splitAt text part
  if parts.getLast? == some [] then parts.dropLast else parts

def Lang.splitEndedAt (text : List Char) (c : Char) : List (List Char) := splitEnded text [c]

def Lang.asciiFields (text : List Char) : List (List Char) :=
  (splitWhere text fun c => asciiSpace (code c)).filter fun part => !part.isEmpty

def Lang.highestByKey {α : Type} (xs : List (Int × α)) : Option α :=
  (xs.foldl (fun held x => match held with
    | some y => some (if y.1 > x.1 then y else x)
    | none => some x) none).map (·.2)

def Lang.lowestByKey {α : Type} (xs : List (Int × α)) : Option α :=
  (xs.foldl (fun held x => match held with
    | some y => some (if y.1 > x.1 then x else y)
    | none => some x) none).map (·.2)

def Lang.highestBy {α : Type} (xs : List α) (f : α → Int) : Option α :=
  highestByKey (xs.map fun x => (f x, x))

def Lang.highestByOrStop {α : Type} (xs : List α) (f : α → Option Int) : Option (Option α) :=
  (xs.mapM f).map fun keys => highestByKey (keys.zip xs)

def Lang.lowestBy {α : Type} (xs : List α) (f : α → Int) : Option α :=
  lowestByKey (xs.map fun x => (f x, x))

def Lang.lowestByOrStop {α : Type} (xs : List α) (f : α → Option Int) : Option (Option α) :=
  (xs.mapM f).map fun keys => lowestByKey (keys.zip xs)

def Lang.highestWith {α β : Type} (xs : List α) (_ more : β → Bool) (f : α → α → β) : Option α :=
  xs.foldl (fun held x => match held with
    | some y => some (if more (f y x) then y else x)
    | none => some x) none

def Lang.lowestWith {α β : Type} (xs : List α) (_ more : β → Bool) (f : α → α → β) : Option α :=
  xs.foldl (fun held x => match held with
    | some y => some (if more (f y x) then x else y)
    | none => some x) none

def Lang.lastPlaceOf {α : Type} (xs : List α) (f : α → Bool) : Option Int :=
  (xs.reverse.findIdx? f).map fun n => Int.ofNat (xs.length - 1 - n)

def Lang.takeWhile {α : Type} (xs : List α) (f : α → Bool) : List α := xs.takeWhile f

def Lang.skipWhile {α : Type} (xs : List α) (f : α → Bool) : List α := xs.dropWhile f

def Lang.mapWhile {α β : Type} : List α → (α → Option β) → List β
  | [], _ => []
  | x :: xs, f => match f x with
    | some y => y :: mapWhile xs f
    | none => []

def Lang.partsWhere {α : Type} (xs : List α) (f : α → Bool) : List (List α) :=
  xs.foldr (fun x parts => match parts with
    | part :: rest => if f x then [] :: part :: rest else (x :: part) :: rest
    | [] => [[x]]) [[]]

def Lang.sameList {α : Type} [BEq α] (xs ys : List α) : Bool := xs == ys

def Lang.otherList {α : Type} [BEq α] (xs ys : List α) : Bool := xs != ys

def Lang.isSorted (xs : List Int) : Bool := (xs.zip xs.tail).all fun (a, b) => decide (a ≤ b)

def Lang.isSortedBy {α : Type} (xs : List α) (f : α → Int) : Bool := isSorted (xs.map f)

def Lang.backChunks {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  (chunks xs.reverse n).map fun parts => parts.map List.reverse

def Lang.runsOf {α : Type} : List α → (α → α → Bool) → List (List α)
  | [], _ => []
  | [x], _ => [[x]]
  | x :: y :: xs, f => match runsOf (y :: xs) f with
    | part :: rest => if f x y then (x :: part) :: rest else [x] :: part :: rest
    | [] => [[x]]

def Lang.partitionPoint {α : Type} (xs : List α) (f : α → Bool) : Int :=
  match searched xs (fun b => b) (fun b => !b) f with
  | .ok n => n
  | .error n => n

def Lang.searchedFor (xs : List Int) (n : Int) : Lang.Result Int Int :=
  searched xs (fun x => decide (x < n)) (fun x => decide (x > n)) fun x => x

def Lang.reduced {α : Type} : List α → (α → α → α) → Option α
  | [], _ => none
  | x :: xs, f => some (xs.foldl f x)

def Lang.isPowerOfTwo (n : Int) : Bool := n > 0 && n == 2 ^ Nat.log2 n.toNat

def Lang.nextPower (high n : Int) : Option Int :=
  let power := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1).toNat + 1)
  if power ≤ high then some power else none

def Lang.divCeil (a b : Int) : Option Int := if b = 0 then none else some ((a + b - 1) / b)

def Lang.nextMultiple (high a b : Int) : Option Int :=
  if b = 0 then none
  else
    let n := (a + b - 1) / b * b
    if n ≤ high then some n else none

def Lang.isMultiple (a b : Int) : Bool := if b = 0 then a == 0 else a % b == 0

def Lang.turned (low : Int) (bits : Nat) (n : Int) : Int := (n - low) % 2 ^ bits + low

def Lang.rotated (low : Int) (bits : Nat) (n k : Int) : Int :=
  let (m, k) := (n % 2 ^ bits, (k % bits).toNat)
  turned low bits (m * 2 ^ k % 2 ^ bits + m / 2 ^ (bits - k))

def Lang.rotatedRight (low : Int) (bits : Nat) (n k : Int) : Int := rotated low bits n (-k)

def Lang.bitsOf (bits : Nat) (n : Int) : List Bool :=
  (List.range bits).map fun k => (n % 2 ^ bits).toNat.testBit k

def Lang.swappedBytes (low : Int) (bits : Nat) (n : Int) : Int :=
  turned low bits ((List.range (bits / 8)).foldl
    (fun sum k => sum * 256 + n % 2 ^ bits / 256 ^ k % 256) 0)

def Lang.reversedBits (low : Int) (bits : Nat) (n : Int) : Int :=
  turned low bits ((bitsOf bits n).foldl (fun sum bit => sum * 2 + (if bit then 1 else 0)) 0)

def Lang.onesIn (bits : Nat) (n : Int) : Int := Int.ofNat ((bitsOf bits n).count true)

def Lang.zerosIn (bits : Nat) (n : Int) : Int := Int.ofNat ((bitsOf bits n).count false)

def Lang.zerosLast (bits : Nat) (n : Int) : Int :=
  Int.ofNat ((bitsOf bits n).takeWhile (!·)).length

def Lang.onesLast (bits : Nat) (n : Int) : Int := Int.ofNat ((bitsOf bits n).takeWhile (·)).length

def Lang.zerosFirst (bits : Nat) (n : Int) : Int :=
  Int.ofNat ((bitsOf bits n).reverse.takeWhile (!·)).length

def Lang.onesFirst (bits : Nat) (n : Int) : Int :=
  Int.ofNat ((bitsOf bits n).reverse.takeWhile (·)).length

def Lang.squareRoot (n : Int) : Option Int :=
  if n < 0 then none
  else some ((List.range 65).reverse.foldl
    (fun root k => if (root + 2 ^ k) * (root + 2 ^ k) ≤ n then root + 2 ^ k else root) 0)

def Lang.logOf (base n : Int) : Option Int :=
  if n ≤ 0 then none
  else some (Int.ofNat ((List.range 128).countP fun k => decide (base ^ (k + 1) ≤ n)))

def Lang.logTwo (n : Int) : Option Int := logOf 2 n

def Lang.logTen (n : Int) : Option Int := logOf 10 n

def Lang.logIn (n base : Int) : Option Int := if base < 2 then none else logOf base n

def Lang.over (low high : Int) (bits : Nat) (n : Int) : Int × Bool :=
  (turned low bits n, decide (n < low ∨ high < n))

def Lang.addedOver (low high : Int) (bits : Nat) (a b : Int) : Int × Bool :=
  over low high bits (a + b)

def Lang.takenOver (low high : Int) (bits : Nat) (a b : Int) : Int × Bool :=
  over low high bits (a - b)

def Lang.timesOver (low high : Int) (bits : Nat) (a b : Int) : Int × Bool :=
  over low high bits (a * b)

def Lang.kept (low high n : Int) : Int := max low (min high n)

def Lang.heldIn (low high n : Int) : Option Int := if low ≤ n ∧ n ≤ high then some n else none

def Lang.timesKept (low high a b : Int) : Int := kept low high (a * b)

def Lang.addedKept (low high a b : Int) : Int := kept low high (a + b)

def Lang.addedHeld (low high a b : Int) : Option Int := heldIn low high (a + b)

def Lang.takenHeld (low high a b : Int) : Option Int := heldIn low high (a - b)

def Lang.addedTurned (low : Int) (bits : Nat) (a b : Int) : Int := turned low bits (a + b)

def Lang.powerHeld (low high a b : Int) : Option Int := (power a b).bind (heldIn low high)

def Lang.powerKept (low high a b : Int) : Int :=
  match power a b with
  | some n => kept low high n
  | none => if a < 0 ∧ b % 2 = 1 then low else high

def Lang.powerMod (m a : Int) : Nat → Nat → Int
  | 0, _ => 1
  | fuel + 1, b =>
    if b = 0 then 1
    else
      let half := powerMod m (a * a % m) fuel (b / 2)
      if b % 2 = 1 then a * half % m else half

def Lang.powerTurned (low : Int) (bits : Nat) (a b : Int) : Int :=
  turned low bits (powerMod (2 ^ bits) (a % 2 ^ bits) 33 b.toNat)

def Lang.shiftedLeft (low : Int) (bits : Nat) (a k : Int) : Int :=
  turned low bits (a * 2 ^ (k % bits).toNat)

def Lang.shiftedRight (bits : Nat) (a k : Int) : Int := a / 2 ^ (k % bits).toNat

def Lang.shiftedLeftHeld (low : Int) (bits : Nat) (a k : Int) : Option Int :=
  if k < bits then some (shiftedLeft low bits a k) else none

def Lang.shiftedRightHeld (bits : Nat) (a k : Int) : Option Int :=
  if k < bits then some (shiftedRight bits a k) else none

def Lang.dividedHeld (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.tdiv a b)

def Lang.leftHeld (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.tmod a b)

def Lang.dividedTurned (low a b : Int) : Option Int :=
  if b = 0 then none else some (if low < 0 ∧ a = low ∧ b = -1 then low else Int.tdiv a b)

def Lang.leftTurned (a b : Int) : Option Int := if b = 0 then none else some (Int.tmod a b)

def Lang.euclid (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.ediv a b)

def Lang.euclidLeft (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.emod a b)

def Lang.isNegative (n : Int) : Bool := decide (n < 0)

def Lang.isPositive (n : Int) : Bool := decide (n > 0)

def Lang.sizeOf (n : Int) : Int := Int.ofNat n.natAbs

def Lang.sizeHeld (high n : Int) : Option Int := if sizeOf n ≤ high then some (sizeOf n) else none

def Lang.sizeTurned (low : Int) (bits : Nat) (n : Int) : Int := turned low bits (sizeOf n)

def Lang.sizeKept (high n : Int) : Int := min high (sizeOf n)

def Lang.minusHeld (low high n : Int) : Option Int := heldIn low high (-n)

def Lang.minusTurned (low : Int) (bits : Nat) (n : Int) : Int := turned low bits (-n)

def Lang.minusKept (high n : Int) : Int := min high (-n)

def Lang.signedOf (bits : Nat) (n : Int) : Int := turned (-2 ^ (bits - 1)) bits n

def Lang.unsignedOf (bits : Nat) (n : Int) : Int := n % 2 ^ bits

def Lang.clamped (n low high : Int) : Option Int :=
  if low ≤ high then some (max low (min high n)) else none

def Lang.middle (a b : Int) : Int := Int.tdiv (a + b) 2

def Lang.sortedByOrStop {α : Type} (xs : List α) (f : α → Option Int) : Option (List α) :=
  if xs.length < 2 then some xs
  else (xs.mapM f).map fun keys =>
    ((keys.zip xs).mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)

def Lang.sortedWith {α β : Type} (xs : List α) (less more : β → Bool) (f : α → α → β) :
    Option (List α) :=
  let before := fun (a b : α × Nat) => less (f a.1 b.1) || (!more (f a.1 b.1) && decide (a.2 < b.2))
  let sorted := xs.zipIdx.mergeSort fun a b => before a b
  let fair := xs.all fun a => xs.all fun b => less (f a b) == more (f b a)
  if fair && decide (sorted.Pairwise fun a b => before a b = true) then some (sorted.map (·.1))
  else none

def Lang.restFrom {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ Int.ofNat xs.length then some (xs.drop n.toNat) else none

def Lang.turnedLeft {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ Int.ofNat xs.length then some (xs.drop n.toNat ++ xs.take n.toNat) else none

def Lang.turnedRight {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ Int.ofNat xs.length then turnedLeft xs (Int.ofNat xs.length - n) else none

def Lang.withoutSwapped {α : Type} (xs : List α) (n : Int) : List α :=
  match xs.getLast? with
  | some last => (xs.set n.toNat last).dropLast
  | none => []

def Lang.withoutRepeatsBy {α β : Type} [BEq β] (xs : List α) (f : α → β) : List α :=
  (xs.foldl (fun held x => match held with
    | y :: _ => if f y == f x then held else x :: held
    | [] => [x]) []).reverse

def Lang.withLast {α : Type} (xs : List α) (x : α) : List α := xs ++ [x]

def Lang.withFirst {α : Type} (xs : List α) (x : α) : List α := x :: xs

def Lang.heldInstead {α : Type} (_ : Option α) (x : α) : Option α := some x

def Lang.heldBefore {α : Type} (x : Option α) (_ : α) : Option α := x

def Lang.given {α : Type} (_ : Option α) (x : α) : α := x

def Lang.withText (text : List Char) (n : Int) (part : List Char) : Option (List Char) :=
  (cutAt text n).map fun (a, b) => a ++ part ++ b

def Lang.withLetter (text : List Char) (n : Int) (c : Char) : Option (List Char) :=
  withText text n [c]

def Lang.withoutPart {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some (xs.take a.toNat ++ xs.drop b.toNat)
  else none

def Lang.withoutLetters (text : List Char) (a b : Int) : Option (List Char) := do
  if b < a then none
  let (first, _) ← cutAt text a
  let (_, last) ← cutAt text b
  some (first ++ last)

def Lang.cutTo (text : List Char) (n : Int) : Option (List Char) :=
  if n ≥ Int.ofNat (size text) then some text else (cutAt text n).map (·.1)

def Lang.letterAt (text : List Char) (n : Int) : Option Char :=
  (cutAt text n).bind fun (_, b) => b.head?

def Lang.withoutLetter (text : List Char) (n : Int) : Option (List Char) :=
  (cutAt text n).bind fun (a, b) => if b.isEmpty then none else some (a ++ b.tail)
