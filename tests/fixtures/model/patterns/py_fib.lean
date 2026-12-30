namespace Fib

def Int.samples : List Int := [0, 1, -1, 2, 5, 4, 6]

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

/-- code: code.py fib -/
def fib (input : Int) : Option Int := do
  let n : Int := input
  let v'1 : (Int × Int) := (0, 1)
  let mut a : Int := v'1.1
  let mut b : Int := v'1.2
  for v'2 in (Lang.range 0 5) do
    let i : Int := v'2
    let v'3 : (Int × Int) := (b, (a + b))
    a := v'3.1
    b := v'3.2
    let v'4 : Int := a
    if (v'4 == 1) then
      b := (b + n)
      pure ()
    pure ()
  return a

def fib.inputs : List Int := [0, 1]

def fib_never_stops : Prop := ∀ input : Int, (fib input).isSome = true

end Fib
