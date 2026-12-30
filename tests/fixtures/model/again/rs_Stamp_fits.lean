namespace StampFits

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Stamp where
  major : Int
  minor : Int
  deriving DecidableEq, Repr, Inhabited

def Stamp.fits (p : Stamp) : Bool := (u8 p.major).isSome && (u8 p.minor).isSome

/-- code: code.rs Stamp.fits -/
def Stamp_fits (input : Stamp × Stamp) : Option (Bool × Bool × Bool) := do
  let self : Stamp := input.1
  let other : Stamp := input.2
  let v'1 : Stamp := ({ major := 1, minor := 4 } : Stamp)
  let v'5 : Bool := (!((decide (self.major < v'1.major)) || (self.major == v'1.major && (decide (self.minor < v'1.minor)))))
  let v'4 : Bool := ((decide (self.major < other.major)) || (self.major == other.major && (decide (self.minor < other.minor))))
  let v'2 : (Int × Int) := (self.minor, 3)
  let v'3 : (Int × Int) := (other.major, 2)
  return (v'5, v'4, (!((decide (v'3.1 < v'2.1)) || (v'3.1 == v'2.1 && (decide (v'3.2 < v'2.2))))))

def Stamp_fits.valid (input : Stamp × Stamp) : Bool := (Stamp.fits input.1) && (Stamp.fits input.2)

def Stamp_fits.inputs : List (Stamp × Stamp) := [((Stamp.mk (0) (0)), (Stamp.mk (0) (0))), ((Stamp.mk (1) (1)), (Stamp.mk (1) (1)))]

def Stamp_fits_never_stops : Prop := ∀ input : Stamp × Stamp, Stamp_fits.valid input = true → (Stamp_fits input).isSome = true

end StampFits
