namespace Nearest

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

structure Span where
  Low : Int
  High : Int
  deriving DecidableEq, Repr, Inhabited

def Span.fits (p : Span) : Bool := (isize p.Low).isSome && (isize p.High).isSome

/-- code: code.go Nearest -/
def Nearest (input : (Option Span) × (Option Span) × Int) : Option Int := do
  let a : Option Span := input.1
  let b : Option Span := input.2.1
  let n : Int := input.2.2
  let mut p : (Option Span) := a
  let v'2 ← if (!(Option.isNone a)) then
    let v'1 ← a
    pure (decide (v'1.Low > n))
  else
    pure true
  if v'2 then
    p := b
    pure ()
  let v'3 ← p
  let low : Int := v'3.Low
  let v'4 ← p
  if (decide (v'4.High < n)) then
    p := a
    pure ()
  let v'5 ← p
  let v'7 : Int := (isize.wrap (v'5.Low - low))
  let v'6 ← a
  let v'9 : Int := (isize.wrap (v'7 + v'6.High))
  let v'8 ← b
  return (isize.wrap (v'9 + v'8.High))

def Nearest.valid (input : (Option Span) × (Option Span) × Int) : Bool := input.1.all (fun x0 => (Span.fits x0)) && input.2.1.all (fun x0 => (Span.fits x0)) && (isize input.2.2).isSome

def Nearest.inputs : List ((Option Span) × (Option Span) × Int) := [(some (Span.mk (0) (0)), some (Span.mk (0) (0)), 0), (some (Span.mk (1) (1)), some (Span.mk (1) (1)), 1)]

def Nearest_never_stops : Prop := ∀ input : (Option Span) × (Option Span) × Int, Nearest.valid input = true → (Nearest input).isSome = true

end Nearest
