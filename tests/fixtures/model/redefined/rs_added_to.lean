namespace AddedTo

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

def k2 (input : Int × Int) : Option (K × K) := do
  let a : Int := input.1
  let b : Int := input.2
  return (({ x0 := a } : K), ({ x0 := b } : K))

def K_add_assign (input : K × K) : Option K := do
  let mut self : K := input.1
  let o : K := input.2
  self := { self with x0 := (Int.tdiv o.x0 2) }
  return self

/-- code: code.rs added_to -/
def added_to (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← k2 (a, b)
  let mut x : K := v'1.1
  let y : K := v'1.2
  let v'2 ← K_add_assign (x, y)
  x := v'2
  return x.x0

def added_to.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def added_to.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def added_to_never_stops : Prop := ∀ input : Int × Int, added_to.valid input = true → (added_to input).isSome = true

end AddedTo
