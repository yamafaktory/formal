namespace Painted

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 9, 8, 10, 7, 6, 5, 4, 3]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.putBack {α : Type} (xs : List α) (at' : Int) (ys : List α) : List α :=
  xs.take at'.toNat ++ ys ++ xs.drop (at'.toNat + ys.length)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def paint (input : (List Int) × Int) : Option (Int × (List Int)) := do
  let mut out : List Int := input.1
  let «by» : Int := input.2
  let v'3 ← (Lang.item out 0)
  out := (List.set out (Int.toNat 0) «by»)
  let v'4 : (List Int) := out
  let v'5 : (List Int) := v'4
  out := (List.reverse v'5)
  return ((Int.ofNat (List.length out)), out)

/-- code: code.rs painted -/
def painted (input : (List Int) × Int × Int) : Option ((List Int) × Int) := do
  let items : List Int := input.1
  let «from» : Int := input.2.1
  let to : Int := input.2.2
  let mut held : (List Int) := items
  let v'1 : (List Int) := held
  let v'2 ← (Lang.cut v'1 «from» to)
  let v'6 ← paint (v'2, 9)
  let v'7 : (List Int) := held
  let v'8 : Int := «from»
  let v'9 ← (Lang.cut v'7 v'8 to)
  held := (Lang.putBack held v'8 v'6.2)
  let n : Int := v'6.1
  let v'10 : (List Int) := held
  let v'11 : Int := «from»
  let v'12 : Int := (Int.ofNat (List.length v'10))
  let v'13 ← (Lang.cut v'10 v'11 v'12)
  let v'14 : (List Int) := v'13
  let mut last : (List Int) := v'14
  let v'15 ← (Lang.item last 0)
  last := (List.set last (Int.toNat 0) 7)
  held := (Lang.putBack held v'11 last)
  let v'16 : (List Int) := last
  let v'17 ← (Lang.cut v'16 0 1)
  let v'18 ← paint (v'17, 5)
  let v'19 : (List Int) := last
  let v'20 ← (Lang.cut v'19 0 1)
  last := (Lang.putBack last 0 v'18.2)
  held := (Lang.putBack held v'11 last)
  let v'21 ← paint (last, 4)
  last := v'21.2
  held := (Lang.putBack held v'11 last)
  return (held, n)

def painted.valid (input : (List Int) × Int × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (usize input.2.1).isSome && (usize input.2.2).isSome

def painted.inputs : List ((List Int) × Int × Int) := [([0], 0, 0), ([1], 1, 1)]

def painted_never_stops : Prop := ∀ input : (List Int) × Int × Int, painted.valid input = true → (painted input).isSome = true

end Painted
