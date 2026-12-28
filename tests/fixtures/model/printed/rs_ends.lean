namespace Ends

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3]

def Lang.repeated {α : Type} (xs : List α) (n : Int) : List α :=
  (List.replicate n.toNat xs).flatten

def Lang.splitList {α : Type} (xs : List α) (n : Int) : Option (List α × List α) :=
  if 0 ≤ n ∧ n ≤ Int.ofNat xs.length then some (xs.take n.toNat, xs.drop n.toNat) else none

def Lang.firstAndRest {α : Type} : List α → Option (α × List α)
  | [] => none
  | x :: rest => some (x, rest)

def Lang.lastAndRest {α : Type} (xs : List α) : Option (α × List α) :=
  xs.getLast?.map fun x => (x, xs.dropLast)

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def ends.run (input : List Int) : Option (Option Int) := do
  let xs : List Int := input
  let v'1 : (Option (Int × (List Int))) := (Lang.firstAndRest xs)
  if (Option.isNone v'1) then
    return none
  let v'2 : (Int × (List Int)) := (Option.getD v'1 default)
  let first : Int := v'2.1
  let rest : (List Int) := v'2.2
  let v'3 : (Option (Int × (List Int))) := (Lang.lastAndRest rest)
  if (Option.isNone v'3) then
    return none
  let v'4 : (Int × (List Int)) := (Option.getD v'3 default)
  let last : Int := v'4.1
  let middle : (List Int) := v'4.2
  let v'6 : (List Int) := middle
  let v'5 ← (usize (Int.tdiv (Int.ofNat (List.length middle)) 2))
  let v'7 ← (Lang.splitList v'6 v'5)
  let left : (List Int) := v'7.1
  let right : (List Int) := v'7.2
  let more : Bool := ((Int.ofNat (List.length (Lang.repeated left 2))) == (Int.ofNat (List.length right)))
  let v'8 ← if more then
    pure first
  else
    pure last
  return (some v'8)

/-- code: code.rs ends -/
def ends (input : List Int) : List (Option Int) := (ends.run input).toList

def ends.valid (input : List Int) : Bool := input.all (fun x0 => (i64 x0).isSome)

def ends.inputs : List (List Int) := [[0], [1]]

def ends_never_stops : Prop := ∀ input : List Int, ends.valid input = true → (ends.run input).isSome = true

end Ends
