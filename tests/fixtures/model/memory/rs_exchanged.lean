namespace Exchanged

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 100, 99, 101]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.lesser (a b : Int) : Int := min a b

def Lang.greater (a b : Int) : Int := max a b

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs exchanged -/
def exchanged (input : Int × Int × (List Int)) : Option (Int × Int × (List Int)) := do
  let a : Int := input.1
  let b : Int := input.2.1
  let items : List Int := input.2.2
  let v'1 : (Int × Int) := (a, b)
  let mut low : Int := v'1.1
  let mut high : Int := v'1.2
  if (decide (low > high)) then
    let v'2 : Int := high
    let v'3 : Int := low
    low := v'2
    high := v'3
    pure ()
  let mut kept : (List Int) := items
  let v'4 : (Option Int) := (List.head? kept)
  if (Option.isSome v'4) then
    let first : Int := (Option.getD v'4 default)
    let v'5 ← (Lang.item kept 0)
    kept := (List.set kept (Int.toNat 0) (Lang.greater first low))
    pure ()
  let v'6 : Int := (Lang.lesser b 100)
  let v'7 : Int := high
  high := v'6
  let old : Int := v'7
  return (low, old, kept)

def exchanged.valid (input : Int × Int × (List Int)) : Bool := (i64 input.1).isSome && (i64 input.2.1).isSome && input.2.2.all (fun x0 => (i64 x0).isSome)

def exchanged.inputs : List (Int × Int × (List Int)) := [(0, 0, [0]), (1, 1, [1])]

def exchanged_never_stops : Prop := ∀ input : Int × Int × (List Int), exchanged.valid input = true → (exchanged input).isSome = true

end Exchanged
