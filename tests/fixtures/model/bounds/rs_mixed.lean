namespace Mixed

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 9, 8, 10, 5]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.oneBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- code: code.rs mixed -/
def mixed (input : (List Int) × Int) : Option (List Int) := do
  let mut state : List Int := input.1
  let n : Int := input.2
  let mut state'1 : (List Int) := state
  for v'2 in (Lang.range 0 3) do
    let item : Int := v'2
    let v'3 ← (Lang.item state'1 item)
    state'1 := (List.set state'1 (Int.toNat item) (Lang.oneBits v'3 n))
    pure ()
  let v'4 ← (u8 (Int.tdiv n 4))
  let v'5 : Int := (usize.wrap (Int.tmod n 4))
  let v'6 ← (Lang.item state'1 v'5)
  state'1 := (List.set state'1 (Int.toNat v'5) 9)
  return state'1

def mixed.valid (input : (List Int) × Int) : Bool := input.1.length == 3 && input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def mixed.inputs : List ((List Int) × Int) := [([0, 0, 0], 0), ([1, 2, 3], 1), ([2, 4, 6], 2), ([3, 6, 9], 3), ([4, 8, 12], 4)]

def mixed_never_stops : Prop := ∀ input : (List Int) × Int, mixed.valid input = true → (mixed input).isSome = true

end Mixed
