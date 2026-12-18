namespace MedianLow

/-- code: vendor/cpython/statistics.py median_low -/
def median_low (data : List Int) : Int :=
  let sorted := data.mergeSort
  let n := sorted.length
  if n % 2 == 1 then sorted[n / 2]! else sorted[n / 2 - 1]!

def median_low.valid (data : List Int) : Bool := !data.isEmpty

def median_low.inputs : List (List Int) := [[3, 1, 2], [4, 1, 3, 2]]

def single : Prop := median_low [5] = 5

end MedianLow
