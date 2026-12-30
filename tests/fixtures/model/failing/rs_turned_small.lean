namespace TurnedSmall

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.allGood {α ε : Type} : List (Result α ε) → Result (List α) ε
  | [] => .ok []
  | .error e :: _ => .error e
  | .ok x :: xs => match allGood xs with
    | .ok ys => .ok (x :: ys)
    | .error e => .error e

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs turned_small -/
def turned_small (input : List Int) : Option (Lang.Result (List Int) Int) := do
  let items : List Int := input
  let v'4 : (List Int) := items
  let v'3 := fun (v'1 : Int) => Id.run do
    let v'2 : (Lang.Result Int Int) ← if (decide (v'1 < 3)) then
      pure (Lang.Result.ok v'1)
    else
      pure (Lang.Result.error v'1)
    return v'2
  return (Lang.allGood (List.reverse (Lang.each v'4 v'3)))

def turned_small.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def turned_small.inputs : List (List Int) := [[0], [1]]

def turned_small_never_stops : Prop := ∀ input : List Int, turned_small.valid input = true → (turned_small input).isSome = true

end TurnedSmall
