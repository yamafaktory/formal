namespace GaugeDouble

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Gauge where
  step : Int
  deriving DecidableEq, Repr, Inhabited

def Gauge.fits (p : Gauge) : Bool := (u8 p.step).isSome

/-- code: code.rs Gauge.double -/
def Gauge_double (input : Gauge × Int) : Option Int := do
  let self : Gauge := input.1
  let n : Int := input.2
  let v'1 ← (u8 (n * 2))
  let v'2 ← (u8 (v'1 + self.step))
  return v'2

def Gauge_double.valid (input : Gauge × Int) : Bool := (Gauge.fits input.1) && (u8 input.2).isSome

def Gauge_double.inputs : List (Gauge × Int) := [((Gauge.mk (0)), 0), ((Gauge.mk (1)), 1)]

def Gauge_double_never_stops : Prop := ∀ input : Gauge × Int, Gauge_double.valid input = true → (Gauge_double input).isSome = true

end GaugeDouble
