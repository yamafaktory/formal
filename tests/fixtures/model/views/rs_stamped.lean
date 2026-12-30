namespace Stamped

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 7, 6, 8]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs stamped -/
def stamped (input : (List Int) × Int) : Option (List Int) := do
  let mut cells : List Int := input.1
  let «at» : Int := input.2
  let v'1 : Int := «at»
  let v'2 ← (Lang.item cells v'1)
  cells := (List.set cells (Int.toNat v'1) 7)
  return cells

def stamped.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (usize input.2).isSome

def stamped.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def stamped_never_stops : Prop := ∀ input : (List Int) × Int, stamped.valid input = true → (stamped input).isSome = true

end Stamped
