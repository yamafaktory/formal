namespace Coupled

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.andHeld {α β : Type} (x : Option α) (y : Option β) : Option β := x.bind fun _ => y

def Lang.oneHeld {α : Type} : Option α → Option α → Option α
  | some x, none => some x
  | none, some y => some y
  | _, _ => none

def Lang.bothHeld {α β : Type} : Option α → Option β → Option (α × β)
  | some x, some y => some (x, y)
  | _, _ => none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs coupled -/
def coupled (input : (Option Int) × (Option Int)) : Option ((Option (Int × Int)) × (Option Int) × (Option Int)) := do
  let n : Option Int := input.1
  let k : Option Int := input.2
  return ((Lang.bothHeld n k), (Lang.oneHeld n k), (Lang.andHeld n k))

def coupled.valid (input : (Option Int) × (Option Int)) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (u8 x0).isSome)

def coupled.inputs : List ((Option Int) × (Option Int)) := [(some 0, some 0), (some 1, some 1)]

def coupled_never_stops : Prop := ∀ input : (Option Int) × (Option Int), coupled.valid input = true → (coupled input).isSome = true

end Coupled
