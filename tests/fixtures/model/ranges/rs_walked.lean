namespace Walked

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u64 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def u64.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Range (T : Type) where
  start : T
  «end» : T
  deriving DecidableEq, Repr, Inhabited

def Range.fits {T : Type} (fitsT : T → Bool) (p : Range T) : Bool := (fitsT p.start) && (fitsT p.«end»)

/-- code: code.rs walked -/
def walked (input : Int × Int × Int) : Option (Int × Bool) := do
  let low : Int := input.1
  let high : Int := input.2.1
  let n : Int := input.2.2
  let v'1 : (Range Int) ← if (decide (low < high)) then
    pure (Range.mk low high : (Range Int))
  else
    pure (Range.mk high low : (Range Int))
  let range : (Range Int) := v'1
  let mut total : Int := 0
  for v'2 in (Lang.range range.start range.end) do
    let «at» : Int := v'2
    let v'3 ← (u64 (total + (u64.wrap «at»)))
    total := v'3
    pure ()
  let even : Int := (u64.wrap (Lang.count (Lang.those (Lang.range range.start range.end) (fun (v'4 : Int) => ((Int.tmod v'4 2) == 0)))))
  let v'5 ← (u64 (total + even))
  return (v'5, (decide (range.start ≤ n) && decide (n < range.end)))

def walked.valid (input : Int × Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2.1).isSome && (u8 input.2.2).isSome

def walked.inputs : List (Int × Int × Int) := [(0, 0, 0), (1, 1, 1)]

def walked_never_stops : Prop := ∀ input : Int × Int × Int, walked.valid input = true → (walked input).isSome = true

end Walked
