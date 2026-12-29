namespace LoopChanged

def Int.samples : List Int := [0, 1, -1, 2, 3]

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

/-- code: code.py loop_changed -/
def loop_changed (input : Int) : Option Int := do
  let n : Int := input
  let mut total : Int := 0
  for v'1 in (Lang.range 0 n) do
    let mut i : Int := v'1
    i := (i * 2)
    total := (total + i)
    pure ()
  return total

def loop_changed.inputs : List Int := [0, 1]

def loop_changed_never_stops : Prop := ∀ input : Int, (loop_changed input).isSome = true

end LoopChanged
