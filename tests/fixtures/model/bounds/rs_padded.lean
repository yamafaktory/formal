namespace Padded

def Int.samples : List Int := [0, 1, -1, 2, 255, 9, 8, 10]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- code: code.rs padded -/
def padded (input : (List Char) × Int) : Option (List Char) := do
  let text : List Char := input.1
  let size : Int := input.2
  let mut held : (List Char) := text
  for _ in Lang.Forever.forever do
    let v'2 : Int := (Int.ofNat (Lang.size held))
    let v'1 ← (u8 (Int.tdiv size 9))
    if (decide (v'2 < (usize.wrap (Int.tmod size 9)))) then
      held := (held ++ ['.'])
      pure ()
    else
      break
    pure ()
  return held

def padded.valid (input : (List Char) × Int) : Bool := (u8 input.2).isSome

def padded.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1)]

def padded_never_stops : Prop := ∀ input : (List Char) × Int, padded.valid input = true → (padded input).isSome = true

end Padded
