namespace CutOut

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 18446744073709551615]

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.mappedOr {α β : Type} (x : Option α) (y : β) (f : α → β) : β := (x.map f).getD y

def Lang.highest (xs : List Int) : Option Int := xs.foldl (fun held x => match held with
  | some y => some (max y x)
  | none => some x) none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure Range (T : Type) where
  start : T
  «end» : T
  deriving DecidableEq, Repr, Inhabited

def Range.fits {T : Type} (fitsT : T → Bool) (p : Range T) : Bool := (fitsT p.start) && (fitsT p.«end»)

/-- code: code.rs cut_out -/
def cut_out (input : (List Int) × Int × Int) : Option (Int × (Option Int)) := do
  let items : List Int := input.1
  let «from» : Int := input.2.1
  let to : Int := input.2.2
  let kept : (Range Int) := (Range.mk «from» to : (Range Int))
  if (decide (kept.end ≤ kept.start)) then
    let v'2 : Int := (max 0 (kept.end - kept.start))
    let v'1 ← (Lang.cut items kept.start kept.end)
    return (v'2, (List.head? v'1))
  let whole : Int := (Lang.mappedOr (Lang.cut items kept.start kept.end) 0 (fun (v'3 : (List Int)) => (Int.ofNat (List.length v'3))))
  let v'5 : Int := whole
  let v'4 ← (Lang.cut items kept.start (Int.ofNat (List.length items)))
  return (v'5, (Lang.highest v'4))

def cut_out.valid (input : (List Int) × Int × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (usize input.2.1).isSome && (usize input.2.2).isSome

def cut_out.inputs : List ((List Int) × Int × Int) := [([0], 0, 0), ([1], 1, 1)]

def cut_out_never_stops : Prop := ∀ input : (List Int) × Int × Int, cut_out.valid input = true → (cut_out input).isSome = true

end CutOut
