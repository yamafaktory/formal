namespace Shorter

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615]

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def tail'1 (input : (List Int) × Int) : Option (List Int) := do
  let items : List Int := input.1
  let n : Int := input.2
  if (n == 0) then
    return items
  let v'1 ← (Lang.cut items 1 (Int.ofNat (List.length items)))
  let v'2 ← (usize (n - 1))
  let v'3 ← tail'1 (v'1, v'2)
  return v'3
partial_fixpoint

/-- code: code.rs shorter -/
def shorter (input : (List Int) × Int) : Option (List Int) := do
  let xs : List Int := input.1
  let n : Int := input.2
  let v'4 ← tail'1 (xs, n)
  return v'4

def shorter.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (usize input.2).isSome

def shorter.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def shorter_never_stops : Prop := ∀ input : (List Int) × Int, shorter.valid input = true → (shorter input).isSome = true

end Shorter
