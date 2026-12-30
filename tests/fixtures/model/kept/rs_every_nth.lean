namespace EveryNth

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 255]

def Lang.everyNth {α : Type} (xs : List α) (n : Int) : Option (List α) :=
  if n ≤ 0 then none
  else some ((xs.zipIdx.filter fun (_, i) => i % n.toNat == 0).map (·.1))

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- code: code.rs every_nth -/
def every_nth (input : (List Int) × Int) : Option (List Int) := do
  let items : List Int := input.1
  let n : Int := input.2
  let v'1 ← (Lang.everyNth items (usize.wrap n))
  return v'1

def every_nth.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (u8 input.2).isSome

def every_nth.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def every_nth_never_stops : Prop := ∀ input : (List Int) × Int, every_nth.valid input = true → (every_nth input).isSome = true

end EveryNth
