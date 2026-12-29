namespace Lower

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

inductive Ordering where
  | Less
  | Equal
  | Greater
  deriving DecidableEq, Repr, Inhabited

def k2 (input : Int × Int) : Option (K × K) := do
  let a : Int := input.1
  let b : Int := input.2
  return (({ x0 := a } : K), ({ x0 := b } : K))

def K_cmp (input : K × K) : Option Ordering := do
  let self : K := input.1
  let o : K := input.2
  let v'2 : Int := o.x0
  let v'3 : Int := self.x0
  return (if (decide (v'2 < v'3)) then Ordering.Less else if (decide (v'2 > v'3)) then Ordering.Greater else Ordering.Equal)

def K_partial_cmp (input : K × K) : Option (Option Ordering) := do
  let self : K := input.1
  let o : K := input.2
  let v'4 ← K_cmp (self, o)
  return (some v'4)

/-- code: code.rs lower -/
def lower (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← k2 (a, b)
  let x : K := v'1.1
  let y : K := v'1.2
  let v'5 ← K_partial_cmp (x, y)
  let v'8 : Int ← if (v'5 == (some Ordering.Less)) then
    pure 1
  else
    let v'6 ← K_partial_cmp (x, y)
    let v'7 : Int ← if (v'6 == (some Ordering.Greater) || v'6 == (some Ordering.Equal)) then
      pure 2
    else
      pure 3
    pure v'7
  return v'8

def lower.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def lower.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def lower_never_stops : Prop := ∀ input : Int × Int, lower.valid input = true → (lower input).isSome = true

end Lower
