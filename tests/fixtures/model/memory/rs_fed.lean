namespace Fed

def Int.samples : List Int := [0, 1, -1, 2, 255]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure Options where
  strict : Bool
  depth : Int
  name : List Char
  deriving DecidableEq, Repr, Inhabited

def Options.fits (p : Options) : Bool := (usize p.depth).isSome

structure Reader where
  options : Options
  held : List Int
  last : Option Int
  deriving DecidableEq, Repr, Inhabited

def Reader.fits (p : Reader) : Bool := (Options.fits p.options) && p.held.all (fun x0 => (u8 x0).isSome) && p.last.all (fun x0 => (u8 x0).isSome)

def Reader_feed (input : Reader × Int) : Option ((List Int) × Reader) := do
  let mut self : Reader := input.1
  let byte : Int := input.2
  if (byte == 0) then
    self := { self with last := none }
    let v'2 : (List Int) := self.held
    self := { self with held := ([] : (List Int)) }
    return (v'2, self)
  self := { self with held := (self.held ++ [byte]) }
  let v'3 : (Option Int) := (some byte)
  let v'4 : (Option Int) := self.last
  self := { self with last := v'3 }
  let before : (Option Int) := v'4
  return ((Option.toList before), self)

/-- code: code.rs fed -/
def fed (input : List Int) : Option ((List Int) × Reader) := do
  let bytes : List Int := input
  let mut reader : Reader := (⟨⟨false, 0, []⟩, [], none⟩ : Reader)
  let mut out : (List Int) := []
  for v'1 in bytes do
    let byte : Int := v'1
    let v'6 : (List Int) := out
    let v'5 ← Reader_feed (reader, byte)
    reader := v'5.2
    let v'7 : (List Int) := v'5.1
    let v'8 : (List Int) := v'6
    out := (List.append v'8 v'7)
    pure ()
  return (out, reader)

def fed.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def fed.inputs : List (List Int) := [[0], [1]]

def fed_never_stops : Prop := ∀ input : List Int, fed.valid input = true → (fed input).isSome = true

end Fed
