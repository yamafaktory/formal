namespace ToldApart

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 200, 199, 201, 4, 7, 6, 8]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.orBadElseOrStop {α ε : Type} (x : Option α) (f : Unit → Option ε) :
    Option (Result α ε) :=
  match x with
  | some x => some (.ok x)
  | none => (f ()).map .error

def Lang.mappedGoodOrStop {α β ε : Type} (r : Result α ε) (f : α → Option β) :
    Option (Result β ε) :=
  match r with
  | .ok x => (f x).map .ok
  | .error e => some (.error e)

def Lang.chainedGood {α β ε : Type} (r : Result α ε) (f : α → Result β ε) : Result β ε :=
  match r with
  | .ok x => f x
  | .error e => .error e

def Lang.chainedGoodOrStop {α β ε : Type} (r : Result α ε) (f : α → Option (Result β ε)) :
    Option (Result β ε) :=
  match r with
  | .ok x => f x
  | .error e => some (.error e)

def Lang.goodMappedElseOrStop {α β ε : Type} (r : Result α ε) (g : ε → Option β)
    (f : α → Option β) : Option (β) :=
  match r with
  | .ok x => f x
  | .error e => g e

def Lang.goodMappedOrOrStop {α β ε : Type} (r : Result α ε) (y : β) (f : α → Option β) :
    Option (β) :=
  goodMappedElseOrStop r (fun _ => some y) f

def Lang.andGood {α β ε : Type} (r : Result α ε) (s : Result β ε) : Result β ε :=
  chainedGood r fun _ => s

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def even_half (input : Int) : Option (Lang.Result Int Int) := do
  let n : Int := input
  let v'1 : (Lang.Result Int Int) ← if ((Int.tmod n 2) == 0) then
    pure (Lang.Result.ok (Int.tdiv n 2))
  else
    pure (Lang.Result.error n)
  return v'1

/-- code: code.rs told_apart -/
def told_apart (input : Int × (Option Int)) : Option ((Lang.Result Int Int) × (Lang.Result Int Int) × Int) := do
  let n : Int := input.1
  let k : Option Int := input.2
  let v'2 ← even_half (n)
  let held : (Lang.Result Int Int) := v'2
  let v'9 : (Lang.Result Int Int) := held
  let v'8 := fun (v'3 : Int) => do
    let v'6 : (Option Int) := k
    let v'5 := fun (_ : Unit) => do
      let v'4 ← (u8 (v'3 + 200))
      return v'4
    let v'7 ← (Lang.orBadElseOrStop v'6 v'5)
    return v'7
  let v'10 ← (Lang.chainedGoodOrStop v'9 v'8)
  let v'14 : (Lang.Result Int Int) := held
  let v'13 := fun (v'11 : Int) => do
    let v'12 ← (u8 (v'11 * 3))
    return v'12
  let v'15 ← (Lang.mappedGoodOrStop v'14 v'13)
  let v'16 ← even_half ((Int.tdiv n 2))
  let v'22 : (Lang.Result Int Int) := (Lang.andGood v'15 v'16)
  let v'20 : (Lang.Result Int Int) := held
  let v'19 := fun (v'17 : Int) => do
    let v'18 ← (u8 (v'17 + 1))
    return v'18
  let v'21 ← (Lang.goodMappedOrOrStop v'20 7 v'19)
  return (v'10, v'22, v'21)

def told_apart.valid (input : Int × (Option Int)) : Bool := (u8 input.1).isSome && input.2.all (fun x0 => (u8 x0).isSome)

def told_apart.inputs : List (Int × (Option Int)) := [(0, some 0), (1, some 1)]

def told_apart_never_stops : Prop := ∀ input : Int × (Option Int), told_apart.valid input = true → (told_apart input).isSome = true

end ToldApart
