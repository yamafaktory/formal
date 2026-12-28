namespace Weighed

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5, 8, 7, 9]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

/-- code: code.rs weighed -/
def weighed (input : List Int) : Option Int := do
  let bits : List Int := input
  let mut sum : Int := 0
  for v'1 in (Lang.range 0 4) do
    let i : Int := v'1
    let v'2 ← (Lang.item bits i)
    if (v'2 == 1) then
      let v'3 ← (Lang.item [8, 4, 2, 1] i)
      let v'4 ← (u32 (sum + v'3))
      sum := v'4
      pure ()
    pure ()
  return sum

def weighed.valid (input : List Int) : Bool := input.length == 4 && input.all (fun x0 => (u8 x0).isSome)

def weighed.inputs : List (List Int) := [[0, 0, 0, 0], [1, 2, 3, 4], [2, 4, 6, 8], [3, 6, 9, 12], [4, 8, 12, 16]]

def weighed_never_stops : Prop := ∀ input : List Int, weighed.valid input = true → (weighed input).isSome = true

end Weighed
