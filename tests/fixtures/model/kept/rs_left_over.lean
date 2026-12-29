namespace LeftOver

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs left_over -/
def left_over (input : (List Int) × Int) : Option ((List Int) × Int) := do
  let items : List Int := input.1
  let low : Int := input.2
  let mut kept : (List Int) := items
  let v'1 : (List Int) := kept
  let v'2 : Unit := ()
  let v'3 : (List Int) := v'1
  kept := (Lang.those v'3 (fun (v'4 : Int) => (decide (v'4 > low))))
  let count : Int := (Int.ofNat (List.length kept))
  kept := (kept ++ [low])
  return (kept, count)

def left_over.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def left_over.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def left_over_never_stops : Prop := ∀ input : (List Int) × Int, left_over.valid input = true → (left_over input).isSome = true

end LeftOver
