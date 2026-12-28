namespace CelsiusWarmer

def Int.samples : List Int := [0, 1, -1, 2, -128, 127]

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def i8.wrap (n : Int) : Int := (n - (-128)) % 2 ^ 8 + (-128)

/-- code: code.go Celsius.Warmer -/
def Celsius_Warmer (input : Int × Int) : Option Int := do
  let c : Int := input.1
  let «by» : Int := input.2
  return (i8.wrap (c + (i8.wrap «by»)))

def Celsius_Warmer.valid (input : Int × Int) : Bool := (i8 input.1).isSome && (i8 input.2).isSome

def Celsius_Warmer.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def Celsius_Warmer_never_stops : Prop := ∀ input : Int × Int, Celsius_Warmer.valid input = true → (Celsius_Warmer input).isSome = true

end CelsiusWarmer
