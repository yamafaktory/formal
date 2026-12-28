namespace WindowMoved

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 255]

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

def Window_Moved.run (input : (Option Window) × Int) : Option (Option Span) := do
  let w : Option Window := input.1
  let «by» : Int := input.2
  if («by» == 0) then
    return none
  let v'1 ← w
  let v'2 ← v'1.Span
  let mut s : Span := v'2
  s := { s with Low := (isize.wrap (s.Low + «by»)) }
  return (some ({ Low := s.Low, High := (isize.wrap (s.High + «by»)) } : Span))

/-- code: code.go Window.Moved -/
def Window_Moved (input : (Option Window) × Int) : List (Option Span) := (Window_Moved.run input).toList

def Window_Moved.valid (input : (Option Window) × Int) : Bool := input.1.all (fun x0 => (Window.fits x0)) && (isize input.2).isSome

def Window_Moved.inputs : List ((Option Window) × Int) := [(some (Window.mk (0) (0) (some (Span.mk (0) (0)))), 0), (some (Window.mk (1) (1) (some (Span.mk (1) (1)))), 1)]

def Window_Moved_never_stops : Prop := ∀ input : (Option Window) × Int, Window_Moved.valid input = true → (Window_Moved.run input).isSome = true

end WindowMoved
