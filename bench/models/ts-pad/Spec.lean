namespace Pad

def units (s : String) : Int := (s.toList.map fun c => if c.val > 0xFFFF then (2 : Int) else 1).sum

def spaces (n : Int) : String := String.mk (List.replicate n.toNat ' ')

/-- code: vendor/es-toolkit/pad.ts pad -/
def pad (input : String × Int) : String :=
  let (s, length) := input
  let left := spaces (Int.fdiv (length - units s) 2) ++ s
  left ++ spaces (length - units left)

def pad.inputs : List (String × Int) := [("abc", 8)]

def centred : Prop := pad ("ab", 4) = " ab "

end Pad
