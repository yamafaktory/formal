namespace LastSeen

def Int.samples : List Int := [0, 1, -1, 2, 7, 6, 8]

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

/-- code: code.py last_seen -/
def last_seen (input : Int) : Option Int := do
  let n : Int := input
  let mut i : Int := 7
  for v'1 in (Lang.range 0 n) do
    i := v'1
    pure ()
  return i

def last_seen.inputs : List Int := [0, 1]

def last_seen_never_stops : Prop := ∀ input : Int, (last_seen input).isSome = true

end LastSeen
