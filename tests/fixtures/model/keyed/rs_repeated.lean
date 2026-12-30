namespace Repeated

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.withItem {α : Type} [Ord α] : List α → α → List α
  | [], x => [x]
  | y :: rest, x => match compare x y with
    | .lt => x :: y :: rest
    | .eq => y :: rest
    | .gt => y :: withItem rest x

def Lang.lacksItem {α : Type} [BEq α] (xs : List α) (x : α) : Bool := !xs.contains x

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs repeated -/
def repeated (input : List Int) : Option (Bool × (List Int)) := do
  let xs : List Int := input
  let mut seen : (List Int) := []
  let mut twice : (List Int) := []
  for v'1 in xs do
    let x : Int := v'1
    let v'2 : (List Int) := seen
    let v'3 : (List Int) := v'2
    let v'4 : Bool := (Lang.lacksItem v'3 x)
    seen := (Lang.withItem v'3 x)
    if (!v'4) then
      twice := (twice ++ [x])
      pure ()
    pure ()
  return (((Int.ofNat (List.length seen)) == (Int.ofNat (List.length xs))), twice)

def repeated.valid (input : List Int) : Bool := input.all (fun x0 => (i64 x0).isSome)

def repeated.inputs : List (List Int) := [[0], [1]]

def repeated_never_stops : Prop := ∀ input : List Int, repeated.valid input = true → (repeated input).isSome = true

end Repeated
