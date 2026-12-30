namespace DefaultInside

def Int.samples : List Int := [0, 1, -1, 2, 255, 17, 16, 18]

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

def K_default (input : Unit) : Option K := do
  return ({ x0 := 17 } : K)

/-- code: code.rs default_inside -/
def default_inside (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let v'1 ← K_default ()
  return (⟨[], v'1⟩ : L).k.x0

def default_inside.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def default_inside.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def default_inside_never_stops : Prop := ∀ input : Int × Int, default_inside.valid input = true → (default_inside input).isSome = true

end DefaultInside
