namespace CountOf

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs count_of, with T = i64 -/
def count_of (input : (List Int) × Int) : Option Int := do
  let items : List Int := input.1
  let wanted : Int := input.2
  return (Lang.count (Lang.those items (fun (v'1 : Int) => (v'1 == wanted))))

def count_of.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def count_of.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def count_of_never_stops : Prop := ∀ input : (List Int) × Int, count_of.valid input = true → (count_of input).isSome = true

end CountOf
