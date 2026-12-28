namespace Heights

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 3, 7, 6, 8]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Tree where
  height : Int
  deriving DecidableEq, Repr, Inhabited

def Tree.fits (p : Tree) : Bool := (usize p.height).isSome

def str_tall (input : List Char) : Option Int := do
  let self : List Char := input
  return (Int.ofNat (Lang.size self))

def Tall_twice'1 (input : List Char) : Option Int := do
  let self : List Char := input
  let v'2 ← str_tall (self)
  let v'3 ← (usize (v'2 * 2))
  return v'3

def u8_tall (input : Int) : Option Int := do
  let self : Int := input
  let v'6 ← (usize ((usize.wrap self) + 1))
  return v'6

def u8_twice (input : Int) : Option Int := do
  let self : Int := input
  return 7

def Tree_tall (input : Tree) : Option Int := do
  let self : Tree := input
  return self.height

def Tall_twice'2 (input : Tree) : Option Int := do
  let self : Tree := input
  let v'11 ← Tree_tall (self)
  let v'12 ← (usize (v'11 * 2))
  return v'12

/-- code: code.rs heights -/
def heights (input : (List Char) × Int × Int) : Option (Int × Int × Int) := do
  let text : List Char := input.1
  let byte : Int := input.2.1
  let height : Int := input.2.2
  let tree : Tree := ({ height := height } : Tree)
  let v'1 ← str_tall (text)
  let v'4 ← Tall_twice'1 (text)
  let v'5 ← (usize (v'1 + v'4))
  let v'7 ← u8_tall (byte)
  let v'8 ← u8_twice (byte)
  let v'9 ← (usize (v'7 + v'8))
  let v'10 ← Tree_tall (tree)
  let v'13 ← Tall_twice'2 (tree)
  let v'14 ← (usize (v'10 + v'13))
  return (v'5, v'9, v'14)

def heights.valid (input : (List Char) × Int × Int) : Bool := (u8 input.2.1).isSome && (usize input.2.2).isSome

def heights.inputs : List ((List Char) × Int × Int) := [([], 0, 0), (['a', '1'], 1, 1)]

def heights_never_stops : Prop := ∀ input : (List Char) × Int × Int, heights.valid input = true → (heights input).isSome = true

end Heights
