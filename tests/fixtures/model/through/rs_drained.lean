namespace Drained

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def Lang.foldOrStop {α β : Type} (xs : List α) (y : β) (f : β → α → Option β) : Option β :=
  xs.foldlM f y

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs drained -/
def drained (input : List (List Int)) : Option ((List Int) × Int) := do
  let mut rows : List (List Int) := input
  let mut rows'1 : (List (List Int)) := rows
  let mut seen : (List Int) := []
  for v'2 in (Lang.range 0 (Int.ofNat (List.length rows'1))) do
    let v'3 ← (Lang.item rows'1 v'2)
    let mut row : (List Int) := v'3
    let v'4 : (List Int) := row
    let v'5 : (List Int) := v'4
    let v'6 : (Option Int) := (List.getLast? v'5)
    row := (List.dropLast v'5)
    rows'1 := (List.set rows'1 (Int.toNat v'2) row)
    if (Option.isSome v'6) then
      let item : Int := (Option.getD v'6 default)
      seen := (seen ++ [item])
      pure ()
    let v'7 : (List Int) := row
    let v'8 : Unit := ()
    let v'9 : (List Int) := v'7
    row := (Lang.those v'9 (fun (v'10 : Int) => (decide (v'10 > 1))))
    rows'1 := (List.set rows'1 (Int.toNat v'2) row)
    pure ()
  let v'11 : (List (List Int)) := rows'1
  let v'12 : (Option (List Int)) := (List.getLast? v'11)
  if (!(Option.isSome v'12)) then
    return (seen, 0)
  let mut last : (List Int) := (Option.getD v'12 default)
  last := (last ++ [1])
  rows'1 := (List.set rows'1 (Int.toNat ((Int.ofNat (List.length v'11)) - 1)) last)
  let n : Int := (Int.ofNat (List.length last))
  let v'17 : (List Int) := seen
  let v'15 : Int := n
  let v'14 ← (Lang.foldOrStop (Lang.each rows'1 (fun (v'13 : (List Int)) => (Int.ofNat (List.length v'13)))) 0 (fun a b => (usize (a + b))))
  let v'16 ← (usize (v'15 + v'14))
  return (v'17, v'16)

def drained.valid (input : List (List Int)) : Bool := input.all (fun x0 => x0.all (fun x1 => (u8 x1).isSome))

def drained.inputs : List (List (List Int)) := [[[0]], [[1]]]

def drained_never_stops : Prop := ∀ input : List (List Int), drained.valid input = true → (drained input).isSome = true

end Drained
