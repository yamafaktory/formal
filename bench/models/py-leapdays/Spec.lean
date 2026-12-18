namespace LeapDays

/-- code: vendor/cpython/calendar.py leapdays -/
def leapdays (years : Int × Int) : Int :=
  let y1 := years.1 - 1
  let y2 := years.2 - 1
  (y2 / 4 - y1 / 4) - (y2 / 100 - y1 / 100) + (y2 / 400 - y1 / 400)

def leapdays.valid (years : Int × Int) : Bool := years.1 ≤ years.2

def leapdays.inputs : List (Int × Int) := [(2000, 2024), (1900, 1901)]

def one_in_2000 : Prop := leapdays (2000, 2001) = 1

end LeapDays
