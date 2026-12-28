namespace Words

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 18446744073709551615]

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs words -/
def words (input : (List Int) × Int) : Option (List Int) := do
  let xs : List Int := input.1
  let n : Int := input.2
  let mut out : (List Int) := []
  let v'1 ← (Lang.cut xs n (Int.ofNat (List.length xs)))
  for v'2 in v'1 do
    let x : Int := v'2
    if (!(List.contains out x)) then
      out := (out ++ [x])
      pure ()
    pure ()
  return out

def words.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i32 x0).isSome) && (usize input.2).isSome

def words.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def words_never_stops : Prop := ∀ input : (List Int) × Int, words.valid input = true → (words input).isSome = true

end Words
