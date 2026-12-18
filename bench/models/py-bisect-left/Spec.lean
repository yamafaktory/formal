namespace BisectLeft

def search (a : Array Int) (x : Int) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if a[mid]! < x then search a x fuel (mid + 1) hi else search a x fuel lo mid
    else lo

/-- code: vendor/cpython/bisect.py bisect_left -/
def bisect_left (input : List Int × Int) : Nat :=
  search input.1.toArray input.2 (input.1.length + 1) 0 input.1.length

def bisect_left.inputs : List (List Int × Int) := [([1, 3, 5], 3)]

def empty_list : Prop := bisect_left ([], 7) = 0

end BisectLeft
