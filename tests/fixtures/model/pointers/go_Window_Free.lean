namespace WindowFree

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 255]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Span where
  Low : Int
  High : Int
  deriving DecidableEq, Repr, Inhabited

def Span.fits (p : Span) : Bool := (isize p.Low).isSome && (isize p.High).isSome

/-- Without mu, next, names: formal cannot model the type, and nothing here reads it. -/
structure Window where
  Size : Int
  Used : Int
  Span : Option Span
  deriving DecidableEq, Repr, Inhabited

def Window.fits (p : Window) : Bool := (isize p.Size).isSome && (u8 p.Used).isSome && p.Span.all (fun x0 => (Span.fits x0))

def Span_Holds (input : Span × Int) : Option Bool := do
  let s : Span := input.1
  let n : Int := input.2
  return ((decide (s.Low ≤ n)) && (decide (n < s.High)))

def Span_Width (input : Option Span) : Option Int := do
  let s : Option Span := input
  let v'5 ← s
  return (isize.wrap (v'5.High - v'5.Low))

/-- code: code.go Window.Free -/
def Window_Free (input : Option Window) : Option Int := do
  let w : Option Window := input
  if (Option.isNone w) then
    return (-1)
  let v'1 ← w
  let v'4 ← if (Option.isSome v'1.Span) then
    let v'2 ← v'1.Span
    let v'3 ← Span_Holds (v'2, v'1.Size)
    pure (!v'3)
  else
    pure false
  if v'4 then
    let v'6 ← Span_Width (v'1.Span)
    let v'7 ← (Lang.nonzero v'1.Size)
    return (isize.wrap (Int.tdiv v'6 v'7))
  let s : Span := ({ Low := 0, High := v'1.Size } : Span)
  let v'8 ← Span_Width ((some s))
  return (isize.wrap (v'8 - (isize.wrap v'1.Used)))

def Window_Free.valid (input : Option Window) : Bool := input.all (fun x0 => (Window.fits x0))

def Window_Free.inputs : List (Option Window) := [some (Window.mk (0) (0) (some (Span.mk (0) (0)))), some (Window.mk (1) (1) (some (Span.mk (1) (1))))]

def Window_Free_never_stops : Prop := ∀ input : Option Window, Window_Free.valid input = true → (Window_Free input).isSome = true

end WindowFree
