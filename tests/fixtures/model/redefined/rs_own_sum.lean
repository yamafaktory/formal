namespace OwnSum

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 5]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

def k2 (input : Int × Int) : Option (K × K) := do
  let a : Int := input.1
  let b : Int := input.2
  return (({ x0 := a } : K), ({ x0 := b } : K))

def K_add (input : K × K) : Option K := do
  let self : K := input.1
  let o : K := input.2
  let v'2 ← (u8 ((Int.tdiv self.x0 2) + (Int.tdiv o.x0 4)))
  return ({ x0 := v'2 } : K)

/-- code: code.rs own_sum -/
def own_sum (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← k2 (a, b)
  let x : K := v'1.1
  let y : K := v'1.2
  let v'3 ← K_add (x, y)
  return v'3.x0

def own_sum.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def own_sum.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def own_sum_never_stops : Prop := ∀ input : Int × Int, own_sum.valid input = true → (own_sum input).isSome = true

end OwnSum
