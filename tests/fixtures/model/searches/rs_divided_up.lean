namespace DividedUp

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.thoseOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option (List α) :=
  xs.filterM f

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def Lang.chunksFrom {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, xs => xs.take n :: chunksFrom n fuel (xs.drop n)

def Lang.chunks {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  if n ≤ 0 then none else some (chunksFrom n.toNat xs.length xs)

def Lang.wholeChunks {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  if n ≤ 0 then none
  else some ((chunksFrom n.toNat xs.length xs).filter fun part => part.length == n.toNat)

def Lang.pieces {α : Type} (xs : List α) (n : Int) : Option (List (List α)) :=
  if n ≤ 0 then none
  else some ((List.range (xs.length + 1 - n.toNat)).map fun i => (xs.drop i).take n.toNat)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- code: code.rs divided_up -/
def divided_up (input : (List Int) × Int) : Option (Int × Int × Int) := do
  let items : List Int := input.1
  let size : Int := input.2
  let size'1 : Int := (usize.wrap size)
  let mut last : Int := 0
  let v'2 ← (Lang.chunks items size'1)
  for v'3 in v'2 do
    let part : (List Int) := v'3
    last := (Int.ofNat (List.length part))
    pure ()
  let v'4 ← (Lang.wholeChunks items size'1)
  let whole : Int := (Lang.count v'4)
  let v'5 ← (Lang.pieces items size'1)
  let v'10 := fun (v'6 : (List Int)) => do
    let v'7 ← (Lang.item v'6 0)
    let v'8 ← (usize (size'1 - 1))
    let v'9 ← (Lang.item v'6 v'8)
    return (decide (v'7 < v'9))
  let v'11 ← (Lang.thoseOrStop v'5 v'10)
  let rising : Int := (Lang.count v'11)
  return (last, whole, rising)

def divided_up.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def divided_up.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def divided_up_never_stops : Prop := ∀ input : (List Int) × Int, divided_up.valid input = true → (divided_up input).isSome = true

end DividedUp
