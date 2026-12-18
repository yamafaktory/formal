namespace BisectSecond

def go (a : Array Int) (x : Int) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if a[mid]! < x then go a x (mid + 1) hi else go a x lo mid
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- code: vendor/cpython/bisect.py bisect_left -/
def bisect_left (input : List Int × Int) : Nat := go input.1.toArray input.2 0 input.1.length

def bisect_left.inputs : List (List Int × Int) := [([2, 4], 3)]

def at_start : Prop := bisect_left ([1, 2], 0) = 0

end BisectSecond
