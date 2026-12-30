namespace FrameRoom

def Int.samples : List Int := [0, 1, -1, 2, -128, 127, -9223372036854775808, 9223372036854775807, 9, 8, 10]

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def i8.wrap (n : Int) : Int := (n - (-128)) % 2 ^ 8 + (-128)

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

structure Head where
  Kind : Int
  Size : Int
  deriving DecidableEq, Repr, Inhabited

def Head.fits (p : Head) : Bool := (i8 p.Kind).isSome && (isize p.Size).isSome

structure Body where
  Head : Head
  Size : Int
  deriving DecidableEq, Repr, Inhabited

def Body.fits (p : Body) : Bool := (Head.fits p.Head) && (isize p.Size).isSome

/-- Without mu: formal cannot model the type, and nothing here reads it. -/
structure Frame where
  Body : Option Body
  Last : Bool
  deriving DecidableEq, Repr, Inhabited

def Frame.fits (p : Frame) : Bool := p.Body.all (fun x0 => (Body.fits x0))

def Celsius_Warmer (input : Int × Int) : Option Int := do
  let c : Int := input.1
  let «by» : Int := input.2
  return (i8.wrap (c + (i8.wrap «by»)))

def Celsius_Freezes (input : Int) : Option Bool := do
  let c : Int := input
  return (decide (c ≤ 0))

def Head_Total (input : Head) : Option Int := do
  let h : Head := input
  return (isize.wrap (h.Size + 9))

/-- code: code.go Frame.Room -/
def Frame_Room (input : (Option Frame) × Int) : Option Int := do
  let f : Option Frame := input.1
  let limit : Int := input.2
  let v'1 ← f
  let v'5 ← if (!v'1.Last) then
    let v'2 ← v'1.Body
    let v'3 ← Celsius_Warmer (v'2.Head.Kind, 1)
    let v'4 ← Celsius_Freezes (v'3)
    pure v'4
  else
    pure true
  if v'5 then
    return 0
  let v'8 : Int := limit
  let v'6 ← v'1.Body
  let v'7 ← Head_Total (v'6.Head)
  return (isize.wrap ((isize.wrap ((isize.wrap (v'8 - v'7)) - v'6.Size)) - v'6.Head.Size))

def Frame_Room.valid (input : (Option Frame) × Int) : Bool := input.1.all (fun x0 => (Frame.fits x0)) && (isize input.2).isSome

def Frame_Room.inputs : List ((Option Frame) × Int) := [(some (Frame.mk (some (Body.mk ((Head.mk (0) (0))) (0))) (false)), 0), (some (Frame.mk (some (Body.mk ((Head.mk (1) (1))) (1))) (true)), 1)]

def Frame_Room_never_stops : Prop := ∀ input : (Option Frame) × Int, Frame_Room.valid input = true → (Frame_Room input).isSome = true

end FrameRoom
