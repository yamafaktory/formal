namespace MeterTwice

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, -9223372036854775808, 9223372036854775807]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

structure Meter where
  total : Int
  seen : List Int
  deriving DecidableEq, Repr, Inhabited

def Meter.fits (p : Meter) : Bool := (i32 p.total).isSome && p.seen.all (fun x0 => (i64 x0).isSome)

def Meter_add (input : Meter × Int) : Option (Int × Meter) := do
  let mut self : Meter := input.1
  let n : Int := input.2
  let v'1 ← (i32 (self.total + n))
  self := { self with total := v'1 }
  let v'2 ← (i64 ((i64.wrap n) + (i64.wrap (Int.ofNat (List.length self.seen)))))
  self := { self with seen := (self.seen ++ [v'2]) }
  return (self.total, self)

/-- code: code.rs Meter.twice -/
def Meter_twice (input : Meter × Int) : Option (Bool × Meter) := do
  let mut self : Meter := input.1
  let n : Int := input.2
  let v'3 ← Meter_add (self, n)
  self := v'3.2
  let first : Int := v'3.1
  let v'5 : Int := first
  let v'4 ← Meter_add (self, (-1))
  self := v'4.2
  let v'6 ← (i32 (v'5 - v'4.1))
  return ((decide (v'6 > self.total)), self)

def Meter_twice.valid (input : Meter × Int) : Bool := (Meter.fits input.1) && (i32 input.2).isSome

def Meter_twice.inputs : List (Meter × Int) := [((Meter.mk (0) ([0])), 0), ((Meter.mk (1) ([1])), 1)]

def Meter_twice_never_stops : Prop := ∀ input : Meter × Int, Meter_twice.valid input = true → (Meter_twice input).isSome = true

end MeterTwice
