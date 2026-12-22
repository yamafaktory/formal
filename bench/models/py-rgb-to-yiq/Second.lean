namespace Luma

def luma (r g b : Float) : Float := 0.30 * r + 0.59 * g + 0.11 * b

def chroma (r b y : Float) : List Float :=
  let red := r - y
  let blue := b - y
  [0.74 * red - 0.27 * blue, 0.48 * red + 0.41 * blue]

/-- code: vendor/cpython/colorsys.py rgb_to_yiq -/
def rgb_to_yiq (input : Float × Float × Float) : List Float :=
  let y := luma input.1 input.2.1 input.2.2
  y :: chroma input.1 input.2.2 y

def rgb_to_yiq.inputs : List (Float × Float × Float) := [(1, 1, 1)]

def two_chromas : Prop := ∀ r b y, (chroma r b y).length = 2

end Luma
