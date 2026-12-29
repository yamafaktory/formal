namespace Put

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.heldInstead {α : Type} (_ : Option α) (x : α) : Option α := some x

def Lang.heldBefore {α : Type} (x : Option α) (_ : α) : Option α := x

def Lang.given {α : Type} (_ : Option α) (x : α) : α := x

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.rs put -/
def put (input : (Option Int) × Int) : Option ((Option Int) × (Option Int) × (Option Int)) := do
  let o : Option Int := input.1
  let n : Int := input.2
  let mut held : (Option Int) := o
  let v'1 : (Option Int) := held
  let v'2 : (Option Int) := v'1
  let v'3 : (Option Int) := (Lang.heldBefore v'2 n)
  held := (Lang.heldInstead v'2 n)
  let before : (Option Int) := v'3
  let mut other : (Option Int) := o
  let v'4 : (Option Int) := other
  let v'5 : Int := (u8.wrap (n + 1))
  let v'6 : (Option Int) := v'4
  let v'7 : Int := (Lang.given v'6 v'5)
  other := (Lang.heldInstead v'6 v'5)
  return (held, before, other)

def put.valid (input : (Option Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def put.inputs : List ((Option Int) × Int) := [(some 0, 0), (some 1, 1)]

def put_never_stops : Prop := ∀ input : (Option Int) × Int, put.valid input = true → (put input).isSome = true

end Put
