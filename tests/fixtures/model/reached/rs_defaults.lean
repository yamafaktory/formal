namespace Defaults

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 255, 4, 3, 5]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.goodOr {α ε : Type} (r : Result α ε) (x : α) : α := (good r).getD x

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

structure Place where
  line : Int
  on : Bool
  deriving DecidableEq, Repr, Inhabited

def Place.fits (p : Place) : Bool := (u32 p.line).isSome

/-- code: code.rs defaults -/
def defaults (input : (Option Place) × (Lang.Result Int (List Char))) : Option (Place × Int × Int) := do
  let place : Option Place := input.1
  let held : Lang.Result Int (List Char) := input.2
  return ((Option.getD place (⟨0, false⟩ : Place)), (Lang.goodOr held (0 : Int)), (Option.getD (Lang.mapped place (fun (v'1 : Place) => (v'1.on, 4))) ((false, 0) : (Bool × Int))).2)

def defaults.valid (input : (Option Place) × (Lang.Result Int (List Char))) : Bool := input.1.all (fun x0 => (Place.fits x0)) && (Lang.good input.2).all (fun x0 => (u8 x0).isSome)

def defaults.inputs : List ((Option Place) × (Lang.Result Int (List Char))) := [(some (Place.mk (0) (false)), (Lang.Result.error [])), (some (Place.mk (1) (true)), (Lang.Result.ok 1))]

def defaults_never_stops : Prop := ∀ input : (Option Place) × (Lang.Result Int (List Char)), defaults.valid input = true → (defaults input).isSome = true

end Defaults
