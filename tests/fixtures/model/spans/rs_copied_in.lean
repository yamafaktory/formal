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
  let v'1 : Int := «at»
  let v'2 ← (usize («at» + (Int.ofNat (List.length part))))
  let v'3 ← (Lang.cut held v'1 v'2)
  let v'4 : (List Int) := v'3
  let v'5 ← (Lang.sameLength v'4 part)
  held := (Lang.putBack held v'1 v'5)
  let v'6 : Int := «at»
  let v'7 ← (Lang.cut held 0 v'6)
  let v'8 : (List Int) := v'7
  held := (Lang.putBack held 0 (Lang.filledWith v'8 1))
  let v'9 : Int := «at»
  let v'10 : Int := (Int.ofNat (List.length held))
  let v'11 ← (Lang.cut held v'9 v'10)
  let v'12 : (List Int) := v'11
  let v'13 ← (Lang.swapped v'12 0 1)
  held := (Lang.putBack held v'9 v'13)
  let v'14 : Int := (Int.ofNat (List.length held))
  let v'15 ← (Lang.cut held 1 v'14)
  let v'16 ← (Lang.item v'15 0)
  held := (Lang.putBack held 1 (List.set v'15 (Int.toNat 0) 8))
  let v'17 ← (Lang.cut held 1 3)
  for v'18 in (Lang.range 0 (Int.ofNat (List.length v'17))) do
    let v'19 ← (Lang.cut held 1 3)
    let v'20 ← (Lang.item v'19 v'18)
    let mut item : Int := v'20
    item := (Int.tdiv item 2)
    held := (Lang.putBack held 1 (List.set v'19 (Int.toNat v'18) item))
    pure ()
  return held

def copied_in.valid (input : (List Int) × (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.1.all (fun x0 => (u8 x0).isSome) && (usize input.2.2).isSome

def copied_in.inputs : List ((List Int) × (List Int) × Int) := [([0], [0], 0), ([1], [1], 1)]

def copied_in_never_stops : Prop := ∀ input : (List Int) × (List Int) × Int, copied_in.valid input = true → (copied_in input).isSome = true

end CopiedIn
