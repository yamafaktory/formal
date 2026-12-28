namespace Minted

def Int.samples : List Int := [0, 1, -1, 2, 255, 200, 199, 201]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Coin where
  worth : Int
  deriving DecidableEq, Repr, Inhabited

def Coin.fits (p : Coin) : Bool := (u8 p.worth).isSome

/-- code: code.rs minted -/
def minted (input : Int) : Option (Lang.Result Coin (List Char)) := do
  let n : Int := input
  let v'2 : (Lang.Result Coin (List Char)) ← if (n == 0) then
    pure (Lang.Result.error ("zero".toList))
  else
    let v'1 ← (u8 (200 + n))
    pure (Lang.Result.ok ({ worth := v'1 } : Coin))
  return v'2

def minted.valid (input : Int) : Bool := (u8 input).isSome

def minted.inputs : List Int := [0, 1]

def minted_never_stops : Prop := ∀ input : Int, minted.valid input = true → (minted input).isSome = true

end Minted
