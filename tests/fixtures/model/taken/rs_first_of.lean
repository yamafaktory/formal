namespace FirstOf

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs first_of -/
def first_of (input : (Int × (Int × Bool)) × Int) : Option Int := do
  let first' : Int × (Int × Bool) := input.1
  let n : Int := input.2
  let a : Int := first'.1
  let b : Int := first'.2.1
  let a'1 : Int := (Int.tdiv a 2)
  let v'2 : Int ← if (decide (n > a'1)) then
    pure b
  else
    pure a'1
  return v'2

def first_of.valid (input : (Int × (Int × Bool)) × Int) : Bool := (u8 input.1.1).isSome && (u8 input.1.2.1).isSome && (u8 input.2).isSome

def first_of.inputs : List ((Int × (Int × Bool)) × Int) := [((0, (0, false)), 0), ((1, (1, true)), 1)]

def first_of_never_stops : Prop := ∀ input : (Int × (Int × Bool)) × Int, first_of.valid input = true → (first_of input).isSome = true

end FirstOf
