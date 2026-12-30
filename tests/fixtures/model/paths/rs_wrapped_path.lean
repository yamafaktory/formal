namespace WrappedPath

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def Lang.mappedOr {α β : Type} (x : Option α) (y : β) (f : α → β) : β := (x.map f).getD y

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Wrapped where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Wrapped.fits (p : Wrapped) : Bool := (u8 p.x0).isSome

/-- code: code.rs wrapped_path -/
def wrapped_path (input : Int) : Option Int := do
  let n : Int := input
  let held : (Option Wrapped) := (Lang.mapped (some n) (fun (v'1 : Int) => ({ x0 := v'1 } : Wrapped)))
  return (Lang.mappedOr held 0 (fun (v'2 : Wrapped) => (Int.tdiv v'2.x0 3)))

def wrapped_path.valid (input : Int) : Bool := (u8 input).isSome

def wrapped_path.inputs : List Int := [0, 1]

def wrapped_path_never_stops : Prop := ∀ input : Int, wrapped_path.valid input = true → (wrapped_path input).isSome = true

end WrappedPath
