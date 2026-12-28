namespace Queued

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def Lang.withLast {α : Type} (xs : List α) (x : α) : List α := xs ++ [x]

def Lang.withFirst {α : Type} (xs : List α) (x : α) : List α := x :: xs

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def queue_front (input : Int) : Option (Option Int) := do
  let n : Int := input
  let mut one : (List Int) := []
  let v'10 : (List Int) := one
  one := (Lang.withFirst v'10 n)
  return (List.head? one)

/-- code: code.rs queued -/
def queued (input : (List Int) × Int) : Option ((List Int) × (Option Int) × (Option Int)) := do
  let v : List Int := input.1
  let n : Int := input.2
  let mut queue : (List Int) := []
  for v'1 in v do
    let x : Int := v'1
    let v'2 : (List Int) := queue
    queue := (Lang.withLast v'2 x)
    pure ()
  let v'3 : (List Int) := queue
  queue := (Lang.withFirst v'3 n)
  let v'4 : (List Int) := queue
  let v'5 : (Option Int) := (List.head? v'4)
  queue := (List.tail v'4)
  let front : (Option Int) := v'5
  if (decide (n > 3)) then
    let v'6 : (List Int) := queue
    let v'7 : (Option Int) := (List.getLast? v'6)
    queue := (List.dropLast v'6)
    pure ()
  let back : (Option Int) := (List.getLast? queue)
  let v'8 : Int := (Option.getD front 1)
  let v'9 : (List Int) := queue
  queue := (Lang.withLast v'9 v'8)
  let v'12 : (List Int) := queue
  let v'11 ← queue_front (n)
  return (v'12, v'11, back)

def queued.valid (input : (List Int) × Int) : Bool := input.1.length == 3 && input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def queued.inputs : List ((List Int) × Int) := [([0, 0, 0], 0), ([1, 2, 3], 1), ([2, 4, 6], 2), ([3, 6, 9], 3), ([4, 8, 12], 4)]

def queued_never_stops : Prop := ∀ input : (List Int) × Int, queued.valid input = true → (queued input).isSome = true

end Queued
