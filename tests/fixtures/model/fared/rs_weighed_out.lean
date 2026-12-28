namespace WeighedOut

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 200, 199, 201]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.goodMappedElse {α β ε : Type} (r : Result α ε) (g : ε → β) (f : α → β) : β :=
  match r with
  | .ok x => f x
  | .error e => g e

def Lang.goodMappedElseOrStop {α β ε : Type} (r : Result α ε) (g : ε → Option β)
    (f : α → Option β) : Option (β) :=
  match r with
  | .ok x => f x
  | .error e => g e

def Lang.goodElseOrStop {α ε : Type} (r : Result α ε) (f : ε → Option α) : Option (α) :=
  goodMappedElseOrStop r f some

def Lang.anyGood {α ε : Type} (r : Result α ε) (f : α → Bool) : Bool :=
  goodMappedElse r (fun _ => false) f

def Lang.anyBad {α ε : Type} (r : Result α ε) (f : ε → Bool) : Bool :=
  goodMappedElse r f fun _ => false

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def even_half (input : Int) : Option (Lang.Result Int Int) := do
  let n : Int := input
  let v'1 : (Lang.Result Int Int) ← if ((Int.tmod n 2) == 0) then
    pure (Lang.Result.ok (Int.tdiv n 2))
  else
    pure (Lang.Result.error n)
  return v'1

/-- code: code.rs weighed_out -/
def weighed_out (input : Int) : Option (Int × Int × (Bool × Bool)) := do
  let n : Int := input
  let v'2 ← even_half (n)
  let held : (Lang.Result Int Int) := v'2
  let v'6 : (Lang.Result Int Int) := held
  let v'5 := fun (v'3 : Int) => do
    let v'4 ← (u8 (v'3 + 1))
    return v'4
  let v'7 ← (Lang.goodElseOrStop v'6 v'5)
  let v'12 : (Lang.Result Int Int) := held
  let v'11 := fun (v'9 : Int) => do
    let v'10 ← (u8 (v'9 + 200))
    return v'10
  let v'14 ← (Lang.goodMappedElseOrStop v'12 (fun (v'13 : Int) => some ((fun (v'8 : Int) => (Int.tdiv v'8 3)) v'13)) v'11)
  return (v'7, v'14, ((Lang.anyGood held (fun (v'15 : Int) => (decide (v'15 > 2)))), (Lang.anyBad held (fun (v'16 : Int) => (decide (v'16 > 2))))))

def weighed_out.valid (input : Int) : Bool := (u8 input).isSome

def weighed_out.inputs : List Int := [0, 1]

def weighed_out_never_stops : Prop := ∀ input : Int, weighed_out.valid input = true → (weighed_out input).isSome = true

end WeighedOut
