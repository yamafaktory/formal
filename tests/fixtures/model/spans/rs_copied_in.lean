namespace CopiedIn

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 8, 7, 9, 3, 4]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.swapped {α : Type} (xs : List α) (i j : Int) : Option (List α) := do
  let x ← item xs i
  let y ← item xs j
  some ((xs.set i.toNat y).set j.toNat x)

def Lang.putBack {α : Type} (xs : List α) (at' : Int) (ys : List α) : List α :=
  xs.take at'.toNat ++ ys ++ xs.drop (at'.toNat + ys.length)

def Lang.sameLength {α : Type} (xs ys : List α) : Option (List α) :=
  if xs.length = ys.length then some ys else none

def Lang.filledWith {α : Type} (xs : List α) (x : α) : List α := xs.map fun _ => x

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs copied_in -/
def copied_in (input : (List Int) × (List Int) × Int) : Option (List Int) := do
  let items : List Int := input.1
  let part : List Int := input.2.1
  let «at» : Int := input.2.2
  let mut held : (List Int) := items
  let v'1 : (List Int) := held
  let v'2 : Int := «at»
  let v'3 ← (usize («at» + (Int.ofNat (List.length part))))
  let v'4 ← (Lang.cut v'1 v'2 v'3)
  let v'5 : (List Int) := v'4
  let v'6 ← (Lang.sameLength v'5 part)
  held := (Lang.putBack held v'2 v'6)
  let v'7 : (List Int) := held
  let v'8 : Int := «at»
  let v'9 ← (Lang.cut v'7 0 v'8)
  let v'10 : (List Int) := v'9
  held := (Lang.putBack held 0 (Lang.filledWith v'10 1))
  let v'11 : (List Int) := held
  let v'12 : Int := «at»
  let v'13 : Int := (Int.ofNat (List.length v'11))
  let v'14 ← (Lang.cut v'11 v'12 v'13)
  let v'15 : (List Int) := v'14
  let v'16 ← (Lang.swapped v'15 0 1)
  held := (Lang.putBack held v'12 v'16)
  let v'17 : (List Int) := held
  let v'18 : Int := (Int.ofNat (List.length v'17))
  let v'19 ← (Lang.cut v'17 1 v'18)
  let v'20 ← (Lang.item v'19 0)
  held := (Lang.putBack held 1 (List.set v'19 (Int.toNat 0) 8))
  let v'21 : (List Int) := held
  let v'22 ← (Lang.cut v'21 1 3)
  for v'23 in (Lang.range 0 (Int.ofNat (List.length v'22))) do
    let v'24 ← (Lang.cut held 1 3)
    let v'25 ← (Lang.item v'24 v'23)
    let mut item : Int := v'25
    item := (Int.tdiv item 2)
    held := (Lang.putBack held 1 (List.set v'24 (Int.toNat v'23) item))
    pure ()
  return held

def copied_in.valid (input : (List Int) × (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.1.all (fun x0 => (u8 x0).isSome) && (usize input.2.2).isSome

def copied_in.inputs : List ((List Int) × (List Int) × Int) := [([0], [0], 0), ([1], [1], 1)]

def copied_in_never_stops : Prop := ∀ input : (List Int) × (List Int) × Int, copied_in.valid input = true → (copied_in input).isSome = true

end CopiedIn
