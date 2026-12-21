namespace Yiq

/-- code: vendor/cpython/colorsys.py rgb_to_yiq -/
def rgb_to_yiq (input : Float × Float × Float) : List Float :=
  let y := 0.30 * input.1 + 0.59 * input.2.1 + 0.11 * input.2.2
  [y, 0.74 * (input.1 - y) - 0.27 * (input.2.2 - y), 0.48 * (input.1 - y) + 0.41 * (input.2.2 - y)]

def rgb_to_yiq.inputs : List (Float × Float × Float) := [(1, 0, 0), (0, 0, 0)]

def three_parts : Prop := ∀ input, (rgb_to_yiq input).length = 3

end Yiq
