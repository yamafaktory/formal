namespace HeaderIsLit

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 3, 8, 7, 9]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def u8.bits : Int := 8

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

def Unit_bit'1 (input : (Unit' (List Int)) × Int) : Option Bool := do
  let self : Unit' (List Int) := input.1
  let «at» : Int := input.2
  let v'1 ← (Lang.item self.cells (Int.tdiv «at» 8))
  let byte : Int := v'1
  let v'3 : Int := byte
  let v'2 ← (Lang.within u8.bits (Int.tmod «at» 8))
  return ((Lang.bothBits v'3 (u8.wrap (1 * 2 ^ (Int.toNat v'2)))) != 0)

/-- code: code.rs Header.is_lit -/
def Header_is_lit (input : Header × Int) : Option Bool := do
  let self : Header := input.1
  let «at» : Int := input.2
  let v'4 ← Unit_bit'1 (self.flags, «at»)
  return v'4

def Header_is_lit.valid (input : Header × Int) : Bool := (Header.fits input.1) && (usize input.2).isSome

def Header_is_lit.inputs : List (Header × Int) := [((Header.mk ((Unit'.mk ([0, 0]))) (0)), 0), ((Header.mk ((Unit'.mk ([1, 2]))) (1)), 1), ((Header.mk ((Unit'.mk ([2, 4]))) (2)), 2), ((Header.mk ((Unit'.mk ([3, 6]))) (3)), 3), ((Header.mk ((Unit'.mk ([4, 8]))) (4)), 4)]

def Header_is_lit_never_stops : Prop := ∀ input : Header × Int, Header_is_lit.valid input = true → (Header_is_lit input).isSome = true

end HeaderIsLit
