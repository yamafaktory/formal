namespace LeapCount

def isleap (year : Int) : Bool := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

/-- code: vendor/cpython/calendar.py leapdays -/
def leapdays (years : Int × Int) : Int :=
  ((List.range (years.2 - years.1).toNat).filter fun i => isleap (years.1 + Int.ofNat i)).length

def leapdays.valid (years : Int × Int) : Bool := years.1 ≤ years.2

def leapdays.inputs : List (Int × Int) := [(1896, 1905)]

def none_in_1900 : Prop := leapdays (1900, 1901) = 0

end LeapCount
