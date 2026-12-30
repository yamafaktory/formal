namespace Dereferenced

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

def L_deref (input : L) : Option K := do
  let self : L := input
  return self.k

/-- code: code.rs dereferenced -/
def dereferenced (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let l : L := ({ v := [a, b], k := ({ x0 := a } : K) } : L)
  let v'1 ← L_deref (l)
  return v'1.x0

def dereferenced.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def dereferenced.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def dereferenced_never_stops : Prop := ∀ input : Int × Int, dereferenced.valid input = true → (dereferenced input).isSome = true

end Dereferenced
