namespace PadSecond

def width (c : Char) : Nat := if c.val < 0x10000 then 1 else 2

/-- code: vendor/es-toolkit/pad.ts pad -/
def pad (input : String × Int) : String :=
  let (s, length) := input
  let used : Int := (s.toList.map width).sum
  let total := max (length - used) 0
  let before := total / 2
  String.mk (List.replicate before.toNat ' ') ++ s ++
    String.mk (List.replicate (total - before).toNat ' ')

def pad.inputs : List (String × Int) := [("x", 3)]

def wide : Prop := pad ("x", 3) = " x "

end PadSecond
