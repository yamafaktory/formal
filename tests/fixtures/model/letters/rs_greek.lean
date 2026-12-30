import Formal.Unicode

namespace Greek

def Int.samples : List Int := [0, 1, -1, 2, 255, 6, 5, 7, 3, 4]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs greek -/
def greek (input : Int) : Option ((List Char) × (List Char)) := do
  let kind : Int := input
  let v'1 : Int := (Int.tmod kind 6)
  let v'6 : (List Char) ← if (v'1 == 0) then
    pure ("ΌΣΟΣ ΣΑΣ".toList)
  else
    let v'5 : (List Char) ← if (v'1 == 1) then
      pure ("AΣ'".toList)
    else
      let v'4 : (List Char) ← if (v'1 == 2) then
        pure ("Σ".toList)
      else
        let v'3 : (List Char) ← if (v'1 == 3) then
          pure ("İstanbul ŉ".toList)
        else
          let v'2 : (List Char) ← if (v'1 == 4) then
            pure ("straße ﬁ".toList)
          else
            pure ("ǅ Ⅷ ٣".toList)
          pure v'2
        pure v'3
      pure v'4
    pure v'5
  let text : (List Char) := v'6
  return ((Formal.Unicode.lower text), (Formal.Unicode.upper text))

def greek.valid (input : Int) : Bool := (u8 input).isSome

def greek.inputs : List Int := [0, 1]

def greek_never_stops : Prop := ∀ input : Int, greek.valid input = true → (greek input).isSome = true

end Greek
