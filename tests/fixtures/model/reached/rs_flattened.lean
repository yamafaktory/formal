namespace Flattened

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def Lang.thenRun {α : Type} (b : Bool) (f : Unit → α) : Option α := if b then some (f ()) else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- code: code.rs flattened -/
def flattened (input : (Option (Option Int)) × Bool) : Option ((Option Int) × (Option Int)) := do
  let items : Option (Option Int) := input.1
  let on : Bool := input.2
  let held : (Option Int) := (Option.join (Lang.thenRun on (fun (_ : Unit) => (Lang.mapped (Option.join items) (fun (v'1 : Int) => (usize.wrap v'1))))))
  return ((Option.join items), held)

def flattened.valid (input : (Option (Option Int)) × Bool) : Bool := input.1.all (fun x0 => x0.all (fun x1 => (u8 x1).isSome))

def flattened.inputs : List ((Option (Option Int)) × Bool) := [(some (some 0), false), (some (some 1), true)]

def flattened_never_stops : Prop := ∀ input : (Option (Option Int)) × Bool, flattened.valid input = true → (flattened input).isSome = true

end Flattened
