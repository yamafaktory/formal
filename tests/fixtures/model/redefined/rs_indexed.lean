namespace Indexed

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure K where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def K.fits (p : K) : Bool := (u8 p.x0).isSome

structure L where
  v : List Int
  k : K
  deriving DecidableEq, Repr, Inhabited

def L.fits (p : L) : Bool := p.v.all (fun x0 => (u8 x0).isSome) && (K.fits p.k)

def L_index (input : L × Int) : Option Int := do
  let self : L := input.1
  let i : Int := input.2
  let v'3 : (List Int) := self.v
  let v'1 ← (usize ((Int.ofNat (List.length self.v)) - 1))
  let v'2 ← (usize (v'1 - i))
  let v'4 ← (Lang.item v'3 v'2)
  return v'4

/-- code: code.rs indexed -/
def indexed (input : Int × Int) : Option Int := do
  let a : Int := input.1
  let b : Int := input.2
  let l : L := ({ v := [a, b], k := ({ x0 := 0 } : K) } : L)
  let v'5 ← L_index (l, 0)
  return v'5

def indexed.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def indexed.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def indexed_never_stops : Prop := ∀ input : Int × Int, indexed.valid input = true → (indexed input).isSome = true

end Indexed
