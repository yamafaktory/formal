namespace Stacked

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure Stack (T : Type) where
  items : List T
  least : Int
  deriving DecidableEq, Repr, Inhabited

def Stack.fits {T : Type} (fitsT : T → Bool) (p : Stack T) : Bool := p.items.all (fun x0 => (fitsT x0)) && (usize p.least).isSome

structure Label (T : Type) where
  x0 : T
  deriving DecidableEq, Repr, Inhabited

def Label.fits {T : Type} (fitsT : T → Bool) (p : Label T) : Bool := (fitsT p.x0)

def Stack_push'1 (input : (Stack Int) × Int) : Option (Stack Int) := do
  let mut self : Stack Int := input.1
  let item : Int := input.2
  if (!(List.contains self.items item)) then
    self := { self with items := (self.items ++ [item]) }
    pure ()
  return self

def Stack_push'2 (input : (Stack Char) × Char) : Option (Stack Char) := do
  let mut self : Stack Char := input.1
  let item : Char := input.2
  if (!(List.contains self.items item)) then
    self := { self with items := (self.items ++ [item]) }
    pure ()
  return self

def Stack_len'3 (input : Stack Int) : Option Int := do
  let self : Stack Int := input
  let v'7 ← (usize ((Int.ofNat (List.length self.items)) + self.least))
  return v'7

def Stack_len'4 (input : Stack Char) : Option Int := do
  let self : Stack Char := input
  let v'9 ← (usize ((Int.ofNat (List.length self.items)) + self.least))
  return v'9

def Label_size (input : Label (List Char)) : Option Int := do
  let self : Label (List Char) := input
  return (Int.ofNat (Lang.size self.x0))

def Stack_new'5 (input : Int) : Option (Stack Int) := do
  let least : Int := input
  return ({ items := [], least := least } : (Stack Int))

def Stack_new'6 (input : Int) : Option (Stack Char) := do
  let least : Int := input
  return ({ items := [], least := least } : (Stack Char))

/-- code: code.rs stacked -/
def stacked (input : (List Int) × (List Char)) : Option (Int × Int) := do
  let items : List Int := input.1
  let text : List Char := input.2
  let v'1 ← Stack_new'5 (2)
  let mut numbers : (Stack Int) := v'1
  for v'2 in items do
    let item : Int := v'2
    let v'3 ← Stack_push'1 (numbers, item)
    numbers := v'3
    pure ()
  let v'4 ← Stack_new'6 (0)
  let mut letters : (Stack Char) := v'4
  for v'5 in text do
    let letter : Char := v'5
    let v'6 ← Stack_push'2 (letters, letter)
    letters := v'6
    pure ()
  let v'8 ← Stack_len'3 (numbers)
  let v'10 ← Stack_len'4 (letters)
  let v'11 ← Label_size (({ x0 := text } : (Label (List Char))))
  let v'12 ← (usize (v'10 + v'11))
  return (v'8, v'12)

def stacked.valid (input : (List Int) × (List Char)) : Bool := input.1.all (fun x0 => (i64 x0).isSome)

def stacked.inputs : List ((List Int) × (List Char)) := [([0], []), ([1], ['a', '1'])]

def stacked_never_stops : Prop := ∀ input : (List Int) × (List Char), stacked.valid input = true → (stacked input).isSome = true

end Stacked
