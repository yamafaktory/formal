namespace WorthOf

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 200, 199, 201]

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

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.foldOrStop {α β : Type} (xs : List α) (y : β) (f : β → α → Option β) : Option β :=
  xs.foldlM f y

def Lang.unlessBad {α ε : Type} (bad : Option ε) (x : α) : Result α ε :=
  match bad with
  | some e => .error e
  | none => .ok x

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Coin where
  worth : Int
  deriving DecidableEq, Repr, Inhabited

def Coin.fits (p : Coin) : Bool := (u8 p.worth).isSome

def minted (input : Int) : Option (Lang.Result Coin (List Char)) := do
  let n : Int := input
  let v'4 : (Lang.Result Coin (List Char)) ← if (n == 0) then
    pure (Lang.Result.error ("zero".toList))
  else
    let v'3 ← (u8 (200 + n))
    pure (Lang.Result.ok ({ worth := v'3 } : Coin))
  return v'4

/-- code: code.rs worth_of -/
def worth_of (input : List Int) : Option (Lang.Result Int (List Char)) := do
  let items : List Int := input
  let mut v'1 : (List Coin) := []
  let mut v'2 : (Option (List Char)) := none
  for v'3 in items do
    let item : Int := v'3
    let v'4 : Bool := (item != 3)
    if (!v'4) then
      continue
    let item : Int := v'3
    let v'5 ← minted (item)
    let v'6 : (Lang.Result Coin (List Char)) := v'5
    if (Lang.isBad v'6) then
      v'2 := (Lang.bad v'6)
      break
    let some v'7 := (Lang.good v'6) | break
    v'1 := (v'1 ++ [v'7])
    pure ()
  let v'8 : (Lang.Result (List Coin) (List Char)) := (Lang.unlessBad v'2 v'1)
  if (Lang.isBad v'8) then
    return (Lang.Result.error (Option.getD (Lang.bad v'8) default))
  let coins : (List Coin) := (Option.getD (Lang.good v'8) default)
  let v'10 ← (Lang.foldOrStop (Lang.each coins (fun (v'9 : Coin) => (usize.wrap v'9.worth))) 0 (fun a b => (usize (a + b))))
  return (Lang.Result.ok v'10)

def worth_of.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def worth_of.inputs : List (List Int) := [[0], [1]]

def worth_of_never_stops : Prop := ∀ input : List Int, worth_of.valid input = true → (worth_of input).isSome = true

end WorthOf
