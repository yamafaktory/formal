namespace Queued

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def Lang.withLast {α : Type} (xs : List α) (x : α) : List α := xs ++ [x]

def Lang.withFirst {α : Type} (xs : List α) (x : α) : List α := x :: xs

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def queue_front (input : Int) : Option (Option Int) := do
  let n : Int := input
  let mut one : (List Int) := []
  let v'15 : (List Int) := one
  let v'16 : (List Int) := v'15
  one := (Lang.withFirst v'16 n)
  return (List.head? one)

/-- code: code.rs queued -/
def queued (input : (List Int) × Int) : Option ((List Int) × (Option Int) × (Option Int)) := do
  let v : List Int := input.1
  let n : Int := input.2
  let mut queue : (List Int) := []
  for v'1 in v do
    let x : Int := v'1
    let v'2 : (List Int) := queue
    let v'3 : (List Int) := v'2
    queue := (Lang.withLast v'3 x)
    pure ()
  let v'4 : (List Int) := queue
  let v'5 : (List Int) := v'4
  queue := (Lang.withFirst v'5 n)
  let v'6 : (List Int) := queue
  let v'7 : (List Int) := v'6
  let v'8 : (Option Int) := (List.head? v'7)
  queue := (List.tail v'7)
  let front : (Option Int) := v'8
  if (decide (n > 3)) then
    let v'9 : (List Int) := queue
    let v'10 : (List Int) := v'9
    let v'11 : (Option Int) := (List.getLast? v'10)
    queue := (List.dropLast v'10)
    pure ()
  let back : (Option Int) := (List.getLast? queue)
  let v'12 : (List Int) := queue
  let v'13 : Int := (Option.getD front 1)
  let v'14 : (List Int) := v'12
  queue := (Lang.withLast v'14 v'13)
  let v'18 : (List Int) := queue
  let v'17 ← queue_front (n)
  return (v'18, v'17, back)

def queued.valid (input : (List Int) × Int) : Bool := input.1.length == 3 && input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def queued.inputs : List ((List Int) × Int) := [([0, 0, 0], 0), ([1, 2, 3], 1), ([2, 4, 6], 2), ([3, 6, 9], 3), ([4, 8, 12], 4)]

def queued_never_stops : Prop := ∀ input : (List Int) × Int, queued.valid input = true → (queued input).isSome = true

end Queued
