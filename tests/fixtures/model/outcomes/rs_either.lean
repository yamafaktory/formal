namespace Either

def Int.samples : List Int := [0, 1, -1, 2, -128, 127, 255, 3, 4, 5, 6, 48, 47, 49]

def Lang.digit (n : Int) : Bool := 48 ≤ n && n ≤ 57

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

def Lang.isGood {α ε : Type} (r : Result α ε) : Bool := (good r).isSome

def Lang.orBad {α ε : Type} (x : Option α) (e : ε) : Result α ε :=
  match x with
  | some x => .ok x
  | none => .error e

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def i8.wrap (n : Int) : Int := (n - (-128)) % 2 ^ 8 + (-128)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

inductive Wrong where
  | Empty
  | Digit (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def Wrong.fits : Wrong → Bool
  | .Empty  => true
  | .Digit y0 => (u8 y0).isSome

def digit (input : Int) : Option (Lang.Result Int Wrong) := do
  let byte : Int := input
  let v'4 : (Lang.Result Int Wrong) ← if (Lang.digit byte) then
    let v'3 ← (u8 (byte - 48))
    pure (Lang.Result.ok v'3)
  else
    pure (Lang.Result.error (Wrong.Digit byte))
  return v'4

/-- code: code.rs either -/
def either (input : (Lang.Result Int Int) × (Option Int)) : Option (Lang.Result Int Bool) := do
  let held : Lang.Result Int Int := input.1
  let other : Option Int := input.2
  let v'9 : (Lang.Result Int Bool) ← if ((Lang.isGood held) && ((Option.getD (Lang.good held) default) == 3)) then
    pure (Lang.Result.error true)
  else
    let v'1 ← if (Lang.isGood held) then
      let n : Int := (Option.getD (Lang.good held) default)
      pure (decide (n > 5))
    else
      pure false
    let v'8 : (Lang.Result Int Bool) ← if v'1 then
      let n : Int := (Option.getD (Lang.good held) default)
      let v'2 ← (i8 (n - 1))
      pure (Lang.Result.ok v'2)
    else
      let v'7 : (Lang.Result Int Bool) ← if (Lang.isGood held) then
        pure (Lang.orBad other false)
      else
        let n : Int := (Option.getD (Lang.bad held) default)
        let v'5 ← digit (n)
        let v'6 ← Lang.good v'5
        pure (Lang.Result.ok (i8.wrap v'6))
      pure v'7
    pure v'8
  return v'9

def either.valid (input : (Lang.Result Int Int) × (Option Int)) : Bool := (Lang.good input.1).all (fun x0 => (i8 x0).isSome) && (Lang.bad input.1).all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (i8 x0).isSome)

def either.inputs : List ((Lang.Result Int Int) × (Option Int)) := [((Lang.Result.error 0), some 0), ((Lang.Result.ok 1), some 1)]

def either_never_stops : Prop := ∀ input : (Lang.Result Int Int) × (Option Int), either.valid input = true → (either input).isSome = true

end Either
