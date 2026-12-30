namespace MeterSettle

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, -9223372036854775808, 9223372036854775807]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

structure Meter where
  total : Int
  seen : List Int
  deriving DecidableEq, Repr, Inhabited

def Meter.fits (p : Meter) : Bool := (i32 p.total).isSome && p.seen.all (fun x0 => (i64 x0).isSome)

def limit (input : Int × Int) : Option Int := do
  let mut n : Int := input.1
  let most : Int := input.2
  if (decide (n ≤ most)) then
    return n
  n := most
  return n

/-- code: code.rs Meter.settle -/
def Meter_settle (input : Meter × Int) : Option Meter := do
  let mut self : Meter := input.1
  let most : Int := input.2
  let v'1 ← limit (self.total, most)
  self := { self with total := v'1 }
  if (self.total == most) then
    let v'2 ← (Lang.item self.seen 0)
    self := { self with seen := (List.set self.seen (Int.toNat 0) 1) }
    pure ()
  return self

def Meter_settle.valid (input : Meter × Int) : Bool := (Meter.fits input.1) && (i32 input.2).isSome

def Meter_settle.inputs : List (Meter × Int) := [((Meter.mk (0) ([0])), 0), ((Meter.mk (1) ([1])), 1)]

def Meter_settle_never_stops : Prop := ∀ input : Meter × Int, Meter_settle.valid input = true → (Meter_settle input).isSome = true

end MeterSettle
