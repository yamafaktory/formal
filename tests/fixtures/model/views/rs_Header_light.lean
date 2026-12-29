namespace HeaderLight

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 3, 8, 7, 9]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def Lang.eitherBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b - (a &&& b))
  | .negSucc a, .ofNat b => .negSucc (a - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def u8.bits : Int := 8

def u8.flip (n : Int) : Int := 255 - n

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure Unit' (S : Type) where
  cells : S
  deriving DecidableEq, Repr, Inhabited

def Unit'.fits {S : Type} (fitsS : S → Bool) (p : Unit' S) : Bool := (fitsS p.cells)

structure Header where
  flags : Unit' (List Int)
  kind : Int
  deriving DecidableEq, Repr, Inhabited

def Header.fits (p : Header) : Bool := (Unit'.fits (fun x0 => x0.length == 2 && x0.all (fun x1 => (u8 x1).isSome)) p.flags) && (u8 p.kind).isSome

def Unit_turn'1 (input : (Unit' (List Int)) × Int × Bool) : Option (Unit' (List Int)) := do
  let mut self : Unit' (List Int) := input.1
  let «at» : Int := input.2.1
  let on : Bool := input.2.2
  let v'1 ← (Lang.within u8.bits (Int.tmod «at» 8))
  let mask : Int := (u8.wrap (1 * 2 ^ (Int.toNat v'1)))
  let v'2 : Int := (Int.tdiv «at» 8)
  let v'3 ← (Lang.item self.cells v'2)
  let v'4 : Int := v'3
  let mut byte : Int := v'4
  if on then
    byte := (Lang.eitherBits byte mask)
    self := { self with cells := (List.set self.cells (Int.toNat v'2) byte) }
    pure ()
  else
    byte := (Lang.bothBits byte (u8.flip mask))
    self := { self with cells := (List.set self.cells (Int.toNat v'2) byte) }
    pure ()
  return self

/-- code: code.rs Header.light -/
def Header_light (input : Header × Int × Bool) : Option Header := do
  let mut self : Header := input.1
  let «at» : Int := input.2.1
  let on : Bool := input.2.2
  let v'5 ← Unit_turn'1 (self.flags, «at», on)
  self := { self with flags := v'5 }
  return self

def Header_light.valid (input : Header × Int × Bool) : Bool := (Header.fits input.1) && (usize input.2.1).isSome

def Header_light.inputs : List (Header × Int × Bool) := [((Header.mk ((Unit'.mk ([0, 0]))) (0)), 0, false), ((Header.mk ((Unit'.mk ([1, 2]))) (1)), 1, true), ((Header.mk ((Unit'.mk ([2, 4]))) (2)), 2, true), ((Header.mk ((Unit'.mk ([3, 6]))) (3)), 3, true), ((Header.mk ((Unit'.mk ([4, 8]))) (4)), 4, true)]

def Header_light_never_stops : Prop := ∀ input : Header × Int × Bool, Header_light.valid input = true → (Header_light input).isSome = true

end HeaderLight
