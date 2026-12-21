namespace Hsv

/-- code: vendor/cpython/colorsys.py hsv_to_rgb -/
def hsv_to_rgb (input : Float × Float × Float) : List Float :=
  let h := input.1
  let s := input.2.1
  let v := input.2.2
  if s == 0.0 then [v, v, v] else
  let i := (h * 6.0).toInt64.toInt
  let f := h * 6.0 - Float.ofInt i
  let p := v * (1.0 - s)
  let q := v * (1.0 - s * f)
  let t := v * (1.0 - s * (1.0 - f))
  match (i % 6).toNat with
  | 0 => [v, t, p]
  | 1 => [q, v, p]
  | 2 => [p, v, t]
  | 3 => [p, q, v]
  | 4 => [t, p, v]
  | _ => [v, p, q]

def hsv_to_rgb.valid (input : Float × Float × Float) : Bool := -1000 ≤ input.1 && input.1 ≤ 1000

def hsv_to_rgb.inputs : List (Float × Float × Float) := [(0.5, 0.5, 0.5), (0.1, 0, 1)]

def one_turn : Prop := (7 : Int) % 6 = 1

end Hsv
