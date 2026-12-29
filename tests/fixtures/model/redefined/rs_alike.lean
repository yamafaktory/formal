namespace Alike

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

structure L where
  v : List Int
  k : K
  deriving DecidableEq, Repr, Inhabited

def L.fits (p : L) : Bool := p.v.all (fun x0 => (u8 x0).isSome) && (K.fits p.k)

inductive E2 where
  | B (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def E2.fits : E2 → Bool
  | .B y0 => (u8 y0).isSome

inductive E1 where
  | A (x0 : Int)
  deriving DecidableEq, Repr, Inhabited

def E1.fits : E1 → Bool
  | .A y0 => (u8 y0).isSome

def L_eq (input : L × L) : Option Bool := do
  let self : L := input.1
  let o : L := input.2
  return true

/-- code: code.rs alike -/
def alike (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← L_eq (({ v := [a], k := ({ x0 := a } : K) } : L), ({ v := [b], k := ({ x0 := b } : K) } : L))
  return (if v'1 then 1 else 0)

def alike.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def alike.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def alike_never_stops : Prop := ∀ input : Int × Int, alike.valid input = true → (alike input).isSome = true

end Alike
