namespace MedianSecond

def insert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Int → List Int
  | [] => []
  | x :: xs => insert x (sort xs)

/-- code: vendor/cpython/statistics.py median_low -/
def median_low (data : List Int) : Int := (sort data)[(data.length - 1) / 2]!

def median_low.valid (data : List Int) : Bool := data.length > 0

def median_low.inputs : List (List Int) := [[2, 1]]

def pair : Prop := median_low [2, 1] = 1

end MedianSecond
