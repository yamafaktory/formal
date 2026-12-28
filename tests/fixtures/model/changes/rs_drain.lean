namespace Drain

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, -2147483648, 2147483647]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def limit (input : Int × Int) : Option Int := do
  let mut n : Int := input.1
  let most : Int := input.2
  if (decide (n ≤ most)) then
    return n
  n := most
  return n

/-- code: code.rs drain -/
def drain (input : (List Int) × Int) : Option ((Option Int) × (List Int) × Int) := do
  let mut xs : List Int := input.1
  let mut n : Int := input.2
  let v'1 ← (i32 (n - 1))
  n := v'1
  let v'2 : (Option Int) := (List.getLast? xs)
  if (Option.isNone v'2) then
    return (none, xs, n)
  let last : Int := (Option.getD v'2 default)
  let old : Int := last
  let v'3 ← (Lang.item xs 0)
  let v'4 ← (i64 (v'3 + old))
  xs := (List.set xs (Int.toNat 0) v'4)
  let v'5 ← limit (n, 1)
  n := v'5
  return ((some old), xs, n)

def drain.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i32 input.2).isSome

def drain.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def drain_never_stops : Prop := ∀ input : (List Int) × Int, drain.valid input = true → (drain input).isSome = true

end Drain
