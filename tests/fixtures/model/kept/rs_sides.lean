namespace Sides

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4]

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.divided {α : Type} (xs : List α) (f : α → Bool) : List α × List α := xs.partition f

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs sides -/
def sides (input : (List Int) × Int) : Option ((List Int) × (List Int) × (List (Int × Bool))) := do
  let items : List Int := input.1
  let n : Int := input.2
  let v'2 : ((List Int) × (List Int)) := (Lang.divided items (fun (v'1 : Int) => (decide (v'1 < n))))
  let low : (List Int) := v'2.1
  let high : (List Int) := v'2.2
  let v'4 : ((List Int) × (List Bool)) := (List.unzip (Lang.each (Lang.numbered items) (fun (v'3 : (Int × Int)) => (v'3.1, (decide (v'3.2 > 3))))))
  let places : (List Int) := v'4.1
  let large : (List Bool) := v'4.2
  return (low, high, (List.zip places large))

def sides.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def sides.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def sides_never_stops : Prop := ∀ input : (List Int) × Int, sides.valid input = true → (sides input).isSome = true

end Sides
