namespace TurnedOver

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.mappedOrStop {α β : Type} (x : Option α) (f : α → Option β) : Option (Option β) :=
  match x with
  | some x => (f x).map some
  | none => some none

def Lang.turnedOut {α ε : Type} : Option (Result α ε) → Result (Option α) ε
  | none => .ok none
  | some (.ok x) => .ok (some x)
  | some (.error e) => .error e

def Lang.turnedIn {α ε : Type} : Result (Option α) ε → Option (Result α ε)
  | .ok none => none
  | .ok (some x) => some (.ok x)
  | .error e => some (.error e)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def even_half (input : Int) : Option (Lang.Result Int Int) := do
  let n : Int := input
  let v'1 : (Lang.Result Int Int) ← if ((Int.tmod n 2) == 0) then
    pure (Lang.Result.ok (Int.tdiv n 2))
  else
    pure (Lang.Result.error n)
  return v'1

/-- code: code.rs turned_over -/
def turned_over (input : Option Int) : Option ((Lang.Result (Option Int) Int) × (Option (Lang.Result Int Int))) := do
  let n : Option Int := input
  let v'3 ← (Lang.mappedOrStop n (fun (v'2 : Int) => even_half (v'2)))
  let held : (Lang.Result (Option Int) Int) := (Lang.turnedOut v'3)
  return (held, (Lang.turnedIn held))

def turned_over.valid (input : Option Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def turned_over.inputs : List (Option Int) := [some 0, some 1]

def turned_over_never_stops : Prop := ∀ input : Option Int, turned_over.valid input = true → (turned_over input).isSome = true

end TurnedOver
