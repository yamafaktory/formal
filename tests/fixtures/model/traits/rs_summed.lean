namespace Summed

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.foldOrStop {α β : Type} (xs : List α) (y : β) (f : β → α → Option β) : Option β :=
  xs.foldlM f y

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Tree where
  height : Int
  deriving DecidableEq, Repr, Inhabited

def Tree.fits (p : Tree) : Bool := (usize p.height).isSome

def u8_tall (input : Int) : Option Int := do
  let self : Int := input
  let v'2 ← (usize ((usize.wrap self) + 1))
  return v'2

def list_u8_tall (input : List Int) : Option Int := do
  let self : List Int := input
  let v'5 : (List Int) := self
  let v'4 := fun (v'1 : Int) => do
    let v'3 ← u8_tall (v'1)
    return v'3
  let v'6 ← (Lang.eachOrStop v'5 v'4)
  let v'7 ← (Lang.foldOrStop v'6 0 (fun a b => (usize (a + b))))
  return v'7

def Tall_twice'1 (input : List Int) : Option Int := do
  let self : List Int := input
  let v'9 ← list_u8_tall (self)
  let v'10 ← (usize (v'9 * 2))
  return v'10

/-- code: code.rs summed -/
def summed (input : List Int) : Option Int := do
  let bytes : List Int := input
  let v'8 ← list_u8_tall (bytes)
  let v'11 ← Tall_twice'1 (bytes)
  let v'12 ← (usize (v'8 + v'11))
  return v'12

def summed.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def summed.inputs : List (List Int) := [[0], [1]]

def summed_never_stops : Prop := ∀ input : List Int, summed.valid input = true → (summed input).isSome = true

end Summed
