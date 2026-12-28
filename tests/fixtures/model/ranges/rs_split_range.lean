namespace SplitRange

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3]

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

structure Range (T : Type) where
  start : T
  «end» : T
  deriving DecidableEq, Repr, Inhabited

def Range.fits {T : Type} (fitsT : T → Bool) (p : Range T) : Bool := (fitsT p.start) && (fitsT p.«end»)

/-- code: code.rs split_range -/
def split_range (input : Range Int) : Option ((Range Int) × (Range Int)) := do
  let range : Range Int := input
  let v'1 ← (u32 ((Int.tdiv range.start 2) + (Int.tdiv range.«end» 2)))
  let middle : Int := v'1
  return ((Range.mk range.start middle : (Range Int)), (Range.mk middle range.«end» : (Range Int)))

def split_range.valid (input : Range Int) : Bool := (Range.fits (fun x0 => (u32 x0).isSome) input)

def split_range.inputs : List (Range Int) := [(Range.mk (0) (0)), (Range.mk (1) (1)), (Range.mk (2) (2)), (Range.mk (3) (3)), (Range.mk (4) (4))]

def split_range_never_stops : Prop := ∀ input : Range Int, split_range.valid input = true → (split_range input).isSome = true

end SplitRange
