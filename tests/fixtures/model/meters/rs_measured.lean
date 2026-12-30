namespace Measured

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 4, 3, 5]

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.clamp (n : Int) : Int := max 0 (min 4294967295 n)

structure Bench (M : Type) where
  meter : M
  runs : Int
  deriving DecidableEq, Repr, Inhabited

def Bench.fits {M : Type} (fitsM : M → Bool) (p : Bench M) : Bool := (fitsM p.meter) && (u32 p.runs).isSome

structure High where
  x0 : Int
  x1 : Bool
  deriving DecidableEq, Repr, Inhabited

def High.fits (p : High) : Bool := (u32 p.x0).isSome

structure Low where
  n : Int
  deriving DecidableEq, Repr, Inhabited

def Low.fits (p : Low) : Bool := (u32 p.n).isSome

def Bench_new'1 (input : High) : Option (Bench High) := do
  let meter : High := input
  return ({ meter := meter, runs := 0 } : (Bench High))

def High_half (input : High) : Option Int := do
  let self : High := input
  return (Int.tdiv self.x0 4)

def Bench_run'2 (input : Bench High) : Option (Int × (Bench High)) := do
  let mut self : Bench High := input
  self := { self with runs := (u32.clamp (self.runs + 1)) }
  let v'2 ← High_half (self.meter)
  return ((u32.clamp (v'2 + self.runs)), self)

def Bench_new'3 (input : Low) : Option (Bench Low) := do
  let meter : Low := input
  return ({ meter := meter, runs := 0 } : (Bench Low))

def Low_read (input : Low) : Option Int := do
  let self : Low := input
  return (Int.tdiv self.n 3)

def Meter_half'5 (input : Low) : Option Int := do
  let self : Low := input
  let v'6 ← Low_read (self)
  return (Int.tdiv v'6 2)

def Bench_run'4 (input : Bench Low) : Option (Int × (Bench Low)) := do
  let mut self : Bench Low := input
  self := { self with runs := (u32.clamp (self.runs + 1)) }
  let v'7 ← Meter_half'5 (self.meter)
  return ((u32.clamp (v'7 + self.runs)), self)

def High_read (input : High) : Option Int := do
  let self : High := input
  let v'9 : Int ← if self.x1 then
    pure self.x0
  else
    pure 0
  return v'9

def largest'6 (input : High × Int) : Option Int := do
  let meter : High := input.1
  let more : Int := input.2
  let v'10 ← High_read (meter)
  return (max v'10 more)

/-- code: code.rs measured -/
def measured (input : Int × Bool) : Option (Int × Int × Int) := do
  let n : Int := input.1
  let on : Bool := input.2
  let v'1 ← Bench_new'1 (({ x0 := n, x1 := on } : High))
  let mut first : (Bench High) := v'1
  let v'3 ← Bench_run'2 (first)
  first := v'3.2
  let v'4 ← Bench_new'3 (({ n := n } : Low))
  let mut second : (Bench Low) := v'4
  let v'5 ← Bench_run'2 (first)
  first := v'5.2
  let v'8 ← Bench_run'4 (second)
  second := v'8.2
  let v'11 ← largest'6 (({ x0 := n, x1 := on } : High), 2)
  return (v'5.1, v'8.1, v'11)

def measured.valid (input : Int × Bool) : Bool := (u32 input.1).isSome

def measured.inputs : List (Int × Bool) := [(0, false), (1, true)]

def measured_never_stops : Prop := ∀ input : Int × Bool, measured.valid input = true → (measured input).isSome = true

end Measured
