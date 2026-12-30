namespace Widths

/-- code: code.rs widths -/
def widths (input : Unit) : Option (Int × Int × Int) := do
  return (2, 4, 16)

def widths.inputs : List Unit := [(), ()]

def widths_never_stops : Prop := ∀ input : Unit, (widths input).isSome = true

end Widths
