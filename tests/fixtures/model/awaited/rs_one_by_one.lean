namespace OneByOne

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 200, 199, 201]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

structure Meter where
  total : Int
  deriving DecidableEq, Repr, Inhabited

def Meter.fits (p : Meter) : Bool := (u8 p.total).isSome

def Meter_lift (input : Meter × Int) : Option (Int × Meter) := do
  let mut self : Meter := input.1
  let «by» : Int := input.2
  self := { self with total := (u8.wrap (self.total + «by»)) }
  return (self.total, self)

/-- code: code.rs one_by_one -/
def one_by_one (input : Int × (List Int)) : Option (Int × Int) := do
  let n : Int := input.1
  let v : List Int := input.2
  let mut meter : Meter := ({ total := n } : Meter)
  let v'1 ← Meter_lift (meter, 3)
  meter := v'1.2
  let first : Int := v'1.1
  for v'2 in v do
    let x : Int := v'2
    let v'3 ← Meter_lift (meter, x)
    meter := v'3.2
    if (decide (v'3.1 > 200)) then
      break
    pure ()
  return (first, meter.total)

def one_by_one.valid (input : Int × (List Int)) : Bool := (u8 input.1).isSome && input.2.length == 3 && input.2.all (fun x0 => (u8 x0).isSome)

def one_by_one.inputs : List (Int × (List Int)) := [(0, [0, 0, 0]), (1, [1, 2, 3]), (2, [2, 4, 6]), (3, [3, 6, 9]), (4, [4, 8, 12])]

def one_by_one_never_stops : Prop := ∀ input : Int × (List Int), one_by_one.valid input = true → (one_by_one input).isSome = true

end OneByOne
