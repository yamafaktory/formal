namespace Agrees

def Int.samples : List Int := [0, 1, -1, 2, 255]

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

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def agrees.run (input : (List Int) × (List Int)) : Option (Option Int) := do
  let mut first : List Int := input.1
  let mut second : List Int := input.2
  let v'1 : ((List Int) × (List Int)) := (first, second)
  let mut first'2 : (List Int) := v'1.1
  let mut second'3 : (List Int) := v'1.2
  let mut count : Int := 0
  for _ in Lang.Forever.forever do
    let v'4 : (List Int) := first'2
    let v'5 : (List Int) := v'4
    let v'6 : (Option Int) := (List.head? v'5)
    first'2 := (List.tail v'5)
    let v'7 : (List Int) := second'3
    let v'8 : (List Int) := v'7
    let v'9 : (Option Int) := (List.head? v'8)
    second'3 := (List.tail v'8)
    let v'10 : ((Option Int) × (Option Int)) := (v'6, v'9)
    if ((Option.isSome v'10.1) && (Option.isSome v'10.2)) then
      let a : Int := (Option.getD v'10.1 default)
      let b : Int := (Option.getD v'10.2 default)
      if (a != b) then
        let v'11 ← (usize (count + 1))
        count := v'11
        pure ()
      pure ()
    else
      if ((Option.isNone v'10.1) && (Option.isNone v'10.2)) then
        return (some count)
      else
        return none
    pure ()
  none

/-- code: code.rs agrees -/
def agrees (input : (List Int) × (List Int)) : List (Option Int) := (agrees.run input).toList

def agrees.valid (input : (List Int) × (List Int)) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (u8 x0).isSome)

def agrees.inputs : List ((List Int) × (List Int)) := [([0], [0]), ([1], [1])]

def agrees_never_stops : Prop := ∀ input : (List Int) × (List Int), agrees.valid input = true → (agrees.run input).isSome = true

end Agrees
