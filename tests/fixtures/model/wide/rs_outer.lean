namespace Outer

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5]

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs outer -/
def outer (input : List Int) : Option Int := do
  let xs : List Int := input
  let a : Int := (xs[0]!)
  let b : Int := (xs[xs.length - 1]!)
  return (Lang.oneBits a b)

def outer.valid (input : List Int) : Bool := input.length == 4 && input.all (fun x0 => (u8 x0).isSome)

def outer.inputs : List (List Int) := [[0, 0, 0, 0], [1, 2, 3, 4], [2, 4, 6, 8], [3, 6, 9, 12], [4, 8, 12, 16]]

def outer_never_stops : Prop := ∀ input : List Int, outer.valid input = true → (outer input).isSome = true

end Outer
