namespace SetUp

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615, 4, 3, 5]

def Lang.lesser (a b : Int) : Int := min a b

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure Options where
  strict : Bool
  depth : Int
  name : List Char
  deriving DecidableEq, Repr, Inhabited

def Options.fits (p : Options) : Bool := (usize p.depth).isSome

def Options_depth (input : Options × Int) : Option Options := do
  let mut self : Options := input.1
  let depth : Int := input.2
  if (decide (depth > self.depth)) then
    self := { self with depth := depth }
    pure ()
  return self

def Options_strict (input : Options × Bool) : Option Options := do
  let mut self : Options := input.1
  let strict : Bool := input.2
  self := { self with strict := strict }
  return self

/-- code: code.rs set_up -/
def set_up (input : (List Char) × Int) : Option Options := do
  let name : List Char := input.1
  let depth : Int := input.2
  let mut options : Options := (⟨false, 0, []⟩ : Options)
  let v'1 ← Options_depth (options, depth)
  options := v'1
  let v'2 ← Options_strict (options, (List.isEmpty name))
  options := v'2
  let v'3 ← Options_depth (options, (Lang.lesser depth 4))
  options := v'3
  options := { options with name := name }
  return options

def set_up.valid (input : (List Char) × Int) : Bool := (usize input.2).isSome

def set_up.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1)]

def set_up_never_stops : Prop := ∀ input : (List Char) × Int, set_up.valid input = true → (set_up input).isSome = true

end SetUp
