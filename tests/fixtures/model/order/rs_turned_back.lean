namespace TurnedBack

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.turnedLeft {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ Int.ofNat xs.length then some (xs.drop n.toNat ++ xs.take n.toNat) else none

def Lang.turnedRight {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ Int.ofNat xs.length then turnedLeft xs (Int.ofNat xs.length - n) else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- code: code.rs turned_back -/
def turned_back (input : (List Int) × Int) : Option (List Int) := do
  let mut items : List Int := input.1
  let count : Int := input.2
  let mut items'1 : (List Int) := items
  let v'2 : Int := (usize.wrap count)
  let v'3 : (List Int) := items'1
  let v'4 ← (Lang.turnedRight v'3 v'2)
  items'1 := v'4
  return items'1

def turned_back.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def turned_back.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def turned_back_never_stops : Prop := ∀ input : (List Int) × Int, turned_back.valid input = true → (turned_back input).isSome = true

end TurnedBack
