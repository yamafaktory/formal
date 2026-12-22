namespace Wheel

def sector (i : Int) (v p q t : Float) : List Float :=
  if i % 6 = 0 then [v, t, p]
  else if i % 6 = 1 then [q, v, p]
  else if i % 6 = 2 then [p, v, t]
  else if i % 6 = 3 then [p, q, v]
  else if i % 6 = 4 then [t, p, v]
  else [v, p, q]

/-- code: vendor/cpython/colorsys.py hsv_to_rgb -/
def hsv_to_rgb (input : Float × Float × Float) : List Float :=
  let turned := input.1 * 6.0
  let whole := if turned < 0 then turned.ceil else turned.floor
  let part := turned - whole
  let s := input.2.1
  let v := input.2.2
  if s == 0.0 then [v, v, v]
  else sector whole.toInt64.toInt v (v * (1.0 - s)) (v * (1.0 - s * part))
    (v * (1.0 - s * (1.0 - part)))

def hsv_to_rgb.valid (input : Float × Float × Float) : Bool := -1000 ≤ input.1 && input.1 ≤ 1000

def hsv_to_rgb.inputs : List (Float × Float × Float) := [(0.9, 1, 1)]

def six_sectors : Prop := ∀ i : Int, i % 6 < 6

end Wheel
