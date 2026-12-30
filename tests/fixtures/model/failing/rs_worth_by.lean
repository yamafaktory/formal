namespace WorthBy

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

def Lang.withEntry {κ ν : Type} [Ord κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (l, w) :: rest, k, v => match compare k l with
    | .lt => (k, v) :: (l, w) :: rest
    | .eq => (l, v) :: rest
    | .gt => (l, w) :: withEntry rest k v

def Lang.mapOf {κ ν : Type} [Ord κ] (xs : List (κ × ν)) : List (κ × ν) :=
  xs.foldl (fun held (k, v) => withEntry held k v) []

def Lang.unlessBad {α ε : Type} (bad : Option ε) (x : α) : Result α ε :=
  match bad with
  | some e => .error e
  | none => .ok x

def Lang.mappedGood {α β ε : Type} (r : Result α ε) (f : α → β) : Result β ε :=
  match r with
  | .ok x => .ok (f x)
  | .error e => .error e

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Coin where
  worth : Int
  deriving DecidableEq, Repr, Inhabited

def Coin.fits (p : Coin) : Bool := (u8 p.worth).isSome

def minted (input : Int) : Option (Lang.Result Coin (List Char)) := do
  let n : Int := input
  let v'3 : (Lang.Result Coin (List Char)) ← if (n == 0) then
    pure (Lang.Result.error ("zero".toList))
  else
    let v'2 ← (u8 (200 + n))
    pure (Lang.Result.ok ({ worth := v'2 } : Coin))
  return v'3

/-- code: code.rs worth_by -/
def worth_by (input : List Int) : Option (Lang.Result (List (Int × Int)) (List Char)) := do
  let items : List Int := input
  let mut v'1 : (List (Int × Int)) := []
  let mut v'2 : (Option (List Char)) := none
  for v'3 in items do
    let item : Int := v'3
    let v'4 ← minted (item)
    let v'6 : (Lang.Result (Int × Int) (List Char)) := (Lang.mappedGood v'4 (fun (v'5 : Coin) => (item, v'5.worth)))
    if (Lang.isBad v'6) then
      v'2 := (Lang.bad v'6)
      break
    let some v'7 := (Lang.good v'6) | break
    v'1 := (v'1 ++ [v'7])
    pure ()
  return (Lang.unlessBad v'2 (Lang.mapOf v'1))

def worth_by.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def worth_by.inputs : List (List Int) := [[0], [1]]

def worth_by_never_stops : Prop := ∀ input : List Int, worth_by.valid input = true → (worth_by input).isSome = true

end WorthBy
