namespace CheckedAll

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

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

def Lang.mappedGood {α β ε : Type} (r : Result α ε) (f : α → β) : Result β ε :=
  match r with
  | .ok x => .ok (f x)
  | .error e => .error e

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs checked_all -/
def checked_all (input : List Int) : Option (Lang.Result Unit Int) := do
  let items : List Int := input
  let v'4 : (List Int) := items
  let v'3 := fun (v'1 : Int) => Id.run do
    let v'2 : (Lang.Result Unit Int) ← if (decide (v'1 > 2)) then
      pure (Lang.Result.error v'1)
    else
      pure (Lang.Result.ok ())
    return v'2
  return (Lang.mappedGood (Lang.allGood (Lang.each v'4 v'3)) (fun (v'5 : (List Unit)) => ()))

def checked_all.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def checked_all.inputs : List (List Int) := [[0], [1]]

def checked_all_never_stops : Prop := ∀ input : List Int, checked_all.valid input = true → (checked_all input).isSome = true

end CheckedAll
