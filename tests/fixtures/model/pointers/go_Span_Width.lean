namespace SpanWidth

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

structure Span where
  Low : Int
  High : Int
  deriving DecidableEq, Repr, Inhabited

def Span.fits (p : Span) : Bool := (isize p.Low).isSome && (isize p.High).isSome

/-- code: code.go Span.Width -/
def Span_Width (input : Option Span) : Option Int := do
  let s : Option Span := input
  let v'1 ← s
  return (isize.wrap (v'1.High - v'1.Low))

def Span_Width.valid (input : Option Span) : Bool := input.all (fun x0 => (Span.fits x0))

def Span_Width.inputs : List (Option Span) := [some (Span.mk (0) (0)), some (Span.mk (1) (1))]

def Span_Width_never_stops : Prop := ∀ input : Option Span, Span_Width.valid input = true → (Span_Width input).isSome = true

end SpanWidth
