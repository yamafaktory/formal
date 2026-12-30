namespace MintedAll

def Int.samples : List Int := [0, 1, -1, 2, 255, 200, 199, 201]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.bad {α ε : Type} : Result α ε → Option ε
  | .ok _ => none
  | .error x => some x

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def Lang.unlessBad {α ε : Type} (bad : Option ε) (x : α) : Result α ε :=
  match bad with
  | some e => .error e
  | none => .ok x

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Coin where
  worth : Int
  deriving DecidableEq, Repr, Inhabited

def Coin.fits (p : Coin) : Bool := (u8 p.worth).isSome

def minted (input : Int) : Option (Lang.Result Coin (List Char)) := do
  let n : Int := input
  let v'2 : (Lang.Result Coin (List Char)) ← if (n == 0) then
    pure (Lang.Result.error ("zero".toList))
  else
    let v'1 ← (u8 (200 + n))
    pure (Lang.Result.ok ({ worth := v'1 } : Coin))
  return v'2

/-- code: code.rs minted_all -/
def minted_all (input : List Int) : Option (Lang.Result (List Coin) (List Char)) := do
  let items : List Int := input
  let mut v'1 : (List Coin) := []
  let mut v'2 : (Option (List Char)) := none
  for v'3 in items do
    let v'5 ← ((fun (v'4 : Int) => minted (v'4)) v'3)
    if (Lang.isBad v'5) then
      v'2 := (Lang.bad v'5)
      break
    let some v'6 := (Lang.good v'5) | break
    v'1 := (v'1 ++ [v'6])
    pure ()
  return (Lang.unlessBad v'2 v'1)

def minted_all.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def minted_all.inputs : List (List Int) := [[0], [1]]

def minted_all_never_stops : Prop := ∀ input : List Int, minted_all.valid input = true → (minted_all input).isSome = true

end MintedAll
