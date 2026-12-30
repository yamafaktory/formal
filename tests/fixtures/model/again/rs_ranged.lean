namespace Ranged

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 18446744073709551615, 100, 99, 101, 10, 9, 11]

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def ranged.run (input : (List Int) × Int × Int) : Option (Option Int) := do
  let xs : List Int := input.1
  let «from» : Int := input.2.1
  let to : Int := input.2.2
  let v'1 : (Option (List Int)) := (Lang.cut xs «from» to)
  if (Option.isNone v'1) then
    return none
  let held : (List Int) := (Option.getD v'1 default)
  let v'2 : (Option (List Int)) := (Lang.cut xs 1 (Int.ofNat (List.length xs)))
  if (Option.isNone v'2) then
    return none
  let last : (List Int) := (Option.getD v'2 default)
  let v'3 : (Option (List Int)) := (Lang.cut xs 0 to)
  if (Option.isNone v'3) then
    return none
  let first : (List Int) := (Option.getD v'3 default)
  let v'4 ← (i64 ((i64.wrap (Int.ofNat (List.length held))) * 100))
  let v'5 ← (i64 ((i64.wrap (Int.ofNat (List.length last))) * 10))
  let v'6 ← (i64 (v'4 + v'5))
  let v'7 ← (i64 (v'6 + (i64.wrap (Int.ofNat (List.length first)))))
  return (some v'7)

/-- code: code.rs ranged -/
def ranged (input : (List Int) × Int × Int) : List (Option Int) := (ranged.run input).toList

def ranged.valid (input : (List Int) × Int × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (usize input.2.1).isSome && (usize input.2.2).isSome

def ranged.inputs : List ((List Int) × Int × Int) := [([0], 0, 0), ([1], 1, 1)]

def ranged_never_stops : Prop := ∀ input : (List Int) × Int × Int, ranged.valid input = true → (ranged.run input).isSome = true

end Ranged
