namespace BoxedUp

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- An error of the code, without its text. -/
inductive Fault where
  | Bad (x0 : Int)
  | Far
  deriving DecidableEq, Repr, Inhabited

def Fault.fits : Fault → Bool
  | .Bad y0 => (u8 y0).isSome
  | .Far  => true

/-- code: code.rs boxed_up -/
def boxed_up (input : List Int) : Option ((List (Option Int)) × (List Fault)) := do
  let items : List Int := input
  return ((Lang.each items (fun (v'1 : Int) => (some v'1))), (Lang.each items (fun (v'2 : Int) => (Fault.Bad v'2))))

def boxed_up.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def boxed_up.inputs : List (List Int) := [[0], [1]]

def boxed_up_never_stops : Prop := ∀ input : List Int, boxed_up.valid input = true → (boxed_up input).isSome = true

end BoxedUp
