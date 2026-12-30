namespace FilledForward

def Int.samples : List Int := [0, 1, -1, 2, 255, 9, 8, 10, 4, 3, 5, 1000, 999, 1001]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def Lang.putBack {α : Type} (xs : List α) (at' : Int) (ys : List α) : List α :=
  xs.take at'.toNat ++ ys ++ xs.drop (at'.toNat + ys.length)

def Lang.filledWith {α : Type} (xs : List α) (x : α) : List α := xs.map fun _ => x

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u16 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 65535 then some n else none

def u16.wrap (n : Int) : Int := (n - 0) % 2 ^ 16 + 0

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

def put (input : (List Int) × Int) : Option (Int × (List Int)) := do
  let mut room : List Int := input.1
  let n : Int := input.2
  let v'10 ← (usize ((usize.wrap (Int.tmod n 4)) + 1))
  let far : Int := v'10
  let v'11 : (List Int) := room
  let v'12 ← (Lang.cut v'11 0 far)
  let v'13 : (List Int) := v'12
  room := (Lang.putBack room 0 (Lang.filledWith v'13 n))
  return (far, room)

def fill_all (input : (List Int) × Int) : Option (Int × (List Int)) := do
  let mut room : List Int := input.1
  let first : Int := input.2
  let mut rest_at : Int := 0
  let mut turns : Int := 0
  let mut n : Int := first
  for _ in Lang.Forever.forever do
    let v'1 : (List Int) := room
    let v'2 ← (Lang.cut v'1 rest_at (Int.ofNat (List.length v'1)))
    if (!(List.isEmpty v'2)) then
      let v'3 : (List Int) := room
      let v'4 : Int := rest_at
      let v'5 : Int := (Int.ofNat (List.length v'3))
      let v'6 ← (Lang.cut v'3 v'4 v'5)
      let v'7 ← (Lang.item v'6 0)
      room := (Lang.putBack room v'4 (List.set v'6 (Int.toNat 0) 1))
      let v'8 : (List Int) := room
      let v'9 ← (Lang.cut v'8 rest_at (Int.ofNat (List.length v'8)))
      let v'14 ← put (v'9, n)
      let v'15 : (List Int) := room
      let v'16 : Int := rest_at
      let v'17 : Int := (Int.ofNat (List.length v'15))
      let v'18 ← (Lang.cut v'15 v'16 v'17)
      room := (Lang.putBack room v'16 v'14.2)
      let far : Int := v'14.1
      let v'19 : (List Int) := room
      let v'20 ← (Lang.cut v'19 rest_at (Int.ofNat (List.length v'19)))
      let v'24 : Int := (Int.ofNat (List.length v'20))
      let v'21 : (List Int) := room
      let v'22 ← (Lang.cut v'21 rest_at (Int.ofNat (List.length v'21)))
      let v'23 ← (Lang.cut v'22 far (Int.ofNat (List.length v'22)))
      let v'25 ← (usize (v'24 - (Int.ofNat (List.length v'23))))
      let v'26 ← (usize (rest_at + v'25))
      rest_at := v'26
      n := (Int.tdiv n 3)
      let v'27 ← (u16 (turns + 1))
      turns := v'27
      pure ()
    else
      break
    pure ()
  return (turns, room)

/-- code: code.rs filled_forward -/
def filled_forward (input : Int) : Option Int := do
  let n : Int := input
  let mut room : (List Int) := (List.replicate (Int.toNat 9) 0)
  let v'28 ← fill_all (room, n)
  room := v'28.2
  let turns : Int := v'28.1
  let v'29 ← (u16 (turns * 1000))
  let mut sum : Int := v'29
  for v'30 in (Lang.numbered room) do
    let «at» : Int := v'30.1
    let held : Int := v'30.2
    let v'32 : Int := (u16.wrap held)
    let v'31 ← (u16 ((u16.wrap «at») + 1))
    let v'33 ← (u16 (v'32 * v'31))
    let v'34 ← (u16 (sum + v'33))
    sum := v'34
    pure ()
  return sum

def filled_forward.valid (input : Int) : Bool := (u8 input).isSome

def filled_forward.inputs : List Int := [0, 1]

def filled_forward_never_stops : Prop := ∀ input : Int, filled_forward.valid input = true → (filled_forward input).isSome = true

end FilledForward
