namespace PartFor

def Int.samples : List Int := [0, 1, -1, 2, 255, 16, 15, 17, 3, 4, 6, 5, 7, 8]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.mappedOrOrStop {α β : Type} (x : Option α) (y : β) (f : α → Option β) : Option (β) :=
  match x with
  | some x => f x
  | none => some y

def Lang.anyOf {α : Type} (xs : List α) (f : α → Bool) : Bool := xs.any f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u16 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 65535 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Range (T : Type) where
  start : T
  «end» : T
  deriving DecidableEq, Repr, Inhabited

def Range.fits {T : Type} (fitsT : T → Bool) (p : Range T) : Bool := (fitsT p.start) && (fitsT p.«end»)

/-- code: code.rs part_for -/
def part_for (input : Int) : Option (Int × Bool) := do
  let n : Int := input
  let «at» : Int := (usize.wrap (Int.tdiv n 16))
  let v'1 : (List Int) := [0, 2, 3, 3, 6]
  let v'3 : Int := «at»
  let v'2 ← (usize («at» + 2))
  let v'11 : (Range Int) := (Range.mk 5 7 : (Range Int))
  let v'10 : (Option (List Int)) := (Lang.cut v'1 v'3 v'2)
  let v'9 := fun (v'4 : (List Int)) => do
    let v'5 ← (Lang.item v'4 0)
    let v'8 : Int := (usize.wrap v'5)
    let v'6 ← (Lang.item v'4 1)
    let v'7 ← (u16 (v'6 + 1))
    return (Range.mk v'8 (usize.wrap v'7) : (Range Int))
  let v'12 ← (Lang.mappedOrOrStop v'10 v'11 v'9)
  let range : (Range Int) := v'12
  let v'13 ← (Lang.cut [(1, 4), (5, 5), (9, 20), (30, 31), (33, 60), (70, 71), (90, 99)] range.start range.end)
  let held : (List (Int × Int)) := v'13
  return ((Int.ofNat (List.length held)), (Lang.anyOf held (fun (v'14 : (Int × Int)) => ((decide (v'14.1 ≤ n)) && (decide (n ≤ v'14.2))))))

def part_for.valid (input : Int) : Bool := (u8 input).isSome

def part_for.inputs : List Int := [0, 1]

def part_for_never_stops : Prop := ∀ input : Int, part_for.valid input = true → (part_for input).isSome = true

end PartFor
