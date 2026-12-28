namespace ByToken

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 9, 8, 10]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

inductive Token where
  | Int (x0 : Int)
  | List (x0 : Int) (x1 : Int)
  | Unit
  deriving DecidableEq, Repr, Inhabited

def Token'isInt : Token → Bool
  | .Int _ => true
  | _ => false

def Token'getInt : Token → Int
  | .Int x0 => (x0)
  | _ => default

def Token'isList : Token → Bool
  | .List _ _ => true
  | _ => false

def Token'getList : Token → Int × Int
  | .List x0 x1 => (x0, x1)
  | _ => default

def Token'fits : Token → Bool
  | .Int y0 => (u8 y0).isSome
  | .List y0 y1 => (u8 y0).isSome && (u8 y1).isSome
  | .Unit  => true

/-- code: code.rs by_token -/
def by_token (input : Int × Int) : Option Int := do
  let kind : Int := input.1
  let n : Int := input.2
  let v'1 : Int := (Int.tmod kind 3)
  let v'3 : Token ← if (v'1 == 0) then
    pure (Token.Int n)
  else
    let v'2 : Token ← if (v'1 == 1) then
      pure (Token.List n 3)
    else
      pure Token.Unit
    pure v'2
  let token : Token := v'3
  let v'6 : Int ← if ((Token'isInt token)) then
    let n'4 : Int := (Token'getInt token)
    pure (Int.tdiv n'4 2)
  else
    let v'5 : Int ← if ((Token'isList token)) then
      let a : Int := (Token'getList token).1
      let b : Int := (Token'getList token).2
      pure (max a b)
    else
      pure 9
    pure v'5
  return v'6

def by_token.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def by_token.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def by_token_never_stops : Prop := ∀ input : Int × Int, by_token.valid input = true → (by_token input).isSome = true

end ByToken
