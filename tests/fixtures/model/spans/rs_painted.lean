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
  let v'2 ← (Lang.item out 0)
  out := (List.set out (Int.toNat 0) «by»)
  let v'3 : (List Int) := out
  out := (List.reverse v'3)
  return ((Int.ofNat (List.length out)), out)

/-- code: code.rs painted -/
def painted (input : (List Int) × Int × Int) : Option ((List Int) × Int) := do
  let items : List Int := input.1
  let «from» : Int := input.2.1
  let to : Int := input.2.2
  let mut held : (List Int) := items
  let v'1 ← (Lang.cut held «from» to)
  let v'4 ← paint (v'1, 9)
  let v'5 : Int := «from»
  let v'6 ← (Lang.cut held v'5 to)
  held := (Lang.putBack held v'5 v'4.2)
  let n : Int := v'4.1
  let v'7 : Int := «from»
  let v'8 : Int := (Int.ofNat (List.length held))
  let v'9 ← (Lang.cut held v'7 v'8)
  let v'10 : (List Int) := v'9
  let mut last : (List Int) := v'10
  let v'11 ← (Lang.item last 0)
  last := (List.set last (Int.toNat 0) 7)
  held := (Lang.putBack held v'7 last)
  let v'12 ← (Lang.cut last 0 1)
  let v'13 ← paint (v'12, 5)
  let v'14 ← (Lang.cut last 0 1)
  last := (Lang.putBack last 0 v'13.2)
  held := (Lang.putBack held v'7 last)
  let v'15 ← paint (last, 4)
  last := v'15.2
  held := (Lang.putBack held v'7 last)
  return (held, n)

def painted.valid (input : (List Int) × Int × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (usize input.2.1).isSome && (usize input.2.2).isSome

def painted.inputs : List ((List Int) × Int × Int) := [([0], 0, 0), ([1], 1, 1)]

def painted_never_stops : Prop := ∀ input : (List Int) × Int × Int, painted.valid input = true → (painted input).isSome = true

end Painted
