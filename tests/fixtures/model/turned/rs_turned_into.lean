namespace TurnedInto

def Int.samples : List Int := [0, 1, -1, 2, 255, 100, 99, 101, 3, 300, 299, 301]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u64 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def u64.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

inductive Low where
  | Bad (x0 : Int)
  | Short
  deriving DecidableEq, Repr, Inhabited

def Low.fits : Low → Bool
  | .Bad y0 => (u8 y0).isSome
  | .Short  => true

inductive High where
  | Low (x0 : Low)
  | Full
  deriving DecidableEq, Repr, Inhabited

def High'fits : High → Bool
  | .Low y0 => (Low.fits y0)
  | .Full  => true

structure Symbol where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Symbol.fits (p : Symbol) : Bool := (u8 p.x0).isSome

def High_from'u8 (input : Int) : Option High := do
  let n : Int := input
  let v'4 : High ← if (n == 0) then
    pure High.Full
  else
    let v'1 ← (u8 (n - 1))
    let v'2 ← (Lang.nonzero v'1)
    let v'3 ← (u8 (Int.tdiv 100 v'2))
    pure (High.Low (Low.Bad v'3))
  return v'4

def u8_from (input : Symbol) : Option Int := do
  let symbol : Symbol := input
  return (Int.tdiv symbol.x0 2)

/-- code: code.rs turned_into -/
def turned_into (input : Int) : Option (High × Int × Int) := do
  let n : Int := input
  let wide : Int := (u64.wrap n)
  let v'5 ← High_from'u8 (n)
  let v'6 ← u8_from (({ x0 := n } : Symbol))
  let v'7 ← (u64 (wide * 300))
  return (v'5, v'6, v'7)

def turned_into.valid (input : Int) : Bool := (u8 input).isSome

def turned_into.inputs : List Int := [0, 1]

def turned_into_never_stops : Prop := ∀ input : Int, turned_into.valid input = true → (turned_into input).isSome = true

end TurnedInto
