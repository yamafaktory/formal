namespace Edited

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4, 5, 6]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.take {α : Type} (xs : List α) (n : Int) : List α := xs.take n.toNat

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def Lang.without {α : Type} (xs : List α) (i : Int) : List α := xs.eraseIdx i.toNat

def Lang.inserted {α : Type} (xs : List α) (i : Int) (x : α) : Option (List α) :=
  if 0 ≤ i ∧ i ≤ Int.ofNat xs.length then some (xs.take i.toNat ++ x :: xs.drop i.toNat)
  else none

def Lang.swapped {α : Type} (xs : List α) (i j : Int) : Option (List α) := do
  let x ← item xs i
  let y ← item xs j
  some ((xs.set i.toNat y).set j.toNat x)

def Lang.sorted (xs : List Int) : List Int := xs.mergeSort

def Lang.withoutRepeats {α : Type} [BEq α] : List α → List α
  | x :: y :: rest =>
    if x == y then withoutRepeats (x :: rest) else x :: withoutRepeats (y :: rest)
  | xs => xs

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs edited -/
def edited (input : (List Int) × Int) : Option (List Int) := do
  let xs : List Int := input.1
  let k : Int := input.2
  let mut held : (List Int) := xs
  let v'1 : (List Int) := held
  let v'2 : (List Int) := v'1
  let v'3 ← (Lang.inserted v'2 1 k)
  held := v'3
  let v'4 : (List Int) := held
  let v'5 : (List Int) := v'4
  let v'6 ← (Lang.item v'5 0)
  let v'7 : Int := v'6
  held := (Lang.without v'5 0)
  let first : Int := v'7
  let v'8 : (List Int) := held
  let v'9 : (List Int) := v'8
  held := (Lang.sorted v'9)
  let v'10 : (List Int) := held
  let v'11 : (List Int) := v'10
  held := (Lang.withoutRepeats v'11)
  let v'13 : (List Int) := held
  let v'14 : (List Int) := (Lang.those xs (fun (v'12 : Int) => (decide (v'12 > first))))
  let v'15 : (List Int) := v'13
  held := (List.append v'15 v'14)
  if (decide ((Int.ofNat (List.length held)) > 3)) then
    let v'16 : (List Int) := held
    let v'17 : (List Int) := v'16
    let v'18 ← (Lang.swapped v'17 0 2)
    held := v'18
    let v'19 : (List Int) := held
    let v'20 : (List Int) := v'19
    held := (Lang.take v'20 5)
    pure ()
  for _ in Lang.Forever.forever do
    let v'22 ← if (decide ((Int.ofNat (List.length held)) > 1)) then
      let v'21 ← (Lang.item held 0)
      pure (v'21 == k)
    else
      pure false
    if v'22 then
      let v'23 : (List Int) := held
      let v'24 : (List Int) := v'23
      let v'25 ← (Lang.item v'24 0)
      let v'26 : Int := v'25
      held := (Lang.without v'24 0)
      pure ()
    else
      break
    pure ()
  return held

def edited.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def edited.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def edited_never_stops : Prop := ∀ input : (List Int) × Int, edited.valid input = true → (edited input).isSome = true

end Edited
