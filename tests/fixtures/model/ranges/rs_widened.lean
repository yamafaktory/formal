namespace Widened

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615, 4294967295]

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.clamp (n : Int) : Int := max 0 (min 18446744073709551615 n)

structure Range (T : Type) where
  start : T
  «end» : T
  deriving DecidableEq, Repr, Inhabited

def Range.fits {T : Type} (fitsT : T → Bool) (p : Range T) : Bool := (fitsT p.start) && (fitsT p.«end»)

structure Span where
  «at» : Range Int
  line : Int
  deriving DecidableEq, Repr, Inhabited

def Span.fits (p : Span) : Bool := (Range.fits (fun x0 => (usize x0).isSome) p.«at») && (u32 p.line).isSome

/-- code: code.rs widened -/
def widened (input : Span × Int) : Option Span := do
  let span : Span := input.1
  let «by» : Int := input.2
  let start : Int := (usize.clamp (span.«at».start - «by»))
  let v'2 : Int := start
  let v'1 ← (usize (span.«at».«end» + «by»))
  return ({ «at» := (Range.mk v'2 v'1 : (Range Int)), line := span.line } : Span)

def widened.valid (input : Span × Int) : Bool := (Span.fits input.1) && (usize input.2).isSome

def widened.inputs : List (Span × Int) := [((Span.mk ((Range.mk (0) (0))) (0)), 0), ((Span.mk ((Range.mk (1) (1))) (1)), 1), ((Span.mk ((Range.mk (2) (2))) (2)), 2), ((Span.mk ((Range.mk (3) (3))) (3)), 3), ((Span.mk ((Range.mk (4) (4))) (4)), 4)]

def widened_never_stops : Prop := ∀ input : Span × Int, widened.valid input = true → (widened input).isSome = true

end Widened
