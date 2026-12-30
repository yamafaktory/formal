namespace Marked

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 255, 128, 127, 129, 8, 7, 9]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

def u32.bits : Int := 32

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Marks where
  mask : List Int
  deriving DecidableEq, Repr, Inhabited

def Marks.fits (p : Marks) : Bool := p.mask.length == 4 && p.mask.all (fun x0 => (u32 x0).isSome)

def Marks_holds (input : Marks × Int) : Option Bool := do
  let self : Marks := input.1
  let byte : Int := input.2
  let v'5 : (List Int) := self.mask
  let v'2 : Int := (usize.wrap byte)
  let v'1 ← (usize (8 * 4))
  let v'3 ← (Lang.nonzero v'1)
  let v'4 ← (usize (Int.tdiv v'2 v'3))
  let v'6 ← (Lang.item v'5 v'4)
  let chunk : Int := v'6
  let v'8 : Int := (usize.wrap byte)
  let v'7 ← (usize (8 * 4))
  let v'9 ← (Lang.nonzero v'7)
  let v'10 ← (usize (Int.tdiv v'8 v'9))
  let v'11 ← (Lang.within u32.bits (Int.tmod v'8 v'9))
  let mask : Int := (u32.wrap (1 * 2 ^ (Int.toNat v'11)))
  return ((Lang.bothBits chunk mask) != 0)

/-- code: code.rs marked -/
def marked (input : Marks × Int) : Option Bool := do
  let marks : Marks := input.1
  let byte : Int := input.2
  let v'12 ← Marks_holds (marks, byte)
  return v'12

def marked.valid (input : Marks × Int) : Bool := (Marks.fits input.1) && (u8 input.2).isSome

def marked.inputs : List (Marks × Int) := [((Marks.mk ([0, 0, 0, 0])), 0), ((Marks.mk ([1, 2, 3, 4])), 1), ((Marks.mk ([2, 4, 6, 8])), 2), ((Marks.mk ([3, 6, 9, 12])), 3), ((Marks.mk ([4, 8, 12, 16])), 4)]

def marked_never_stops : Prop := ∀ input : Marks × Int, marked.valid input = true → (marked input).isSome = true

end Marked
