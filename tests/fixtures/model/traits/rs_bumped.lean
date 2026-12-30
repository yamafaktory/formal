namespace Bumped

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 3, 5, 4, 6]

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32_bump (input : Int × Int) : Option Int := do
  let mut self : Int := input.1
  let «by» : Int := input.2
  let v'1 ← (u32 (self + «by»))
  self := v'1
  return self

def Bump_bump_twice'1 (input : Int) : Option Int := do
  let mut self : Int := input
  let v'2 ← u32_bump (self, 2)
  self := v'2
  let v'3 ← u32_bump (self, 5)
  self := v'3
  return self

/-- code: code.rs bumped -/
def bumped (input : Int) : Option Int := do
  let n : Int := input
  let mut held : Int := n
  let v'4 ← Bump_bump_twice'1 (held)
  held := v'4
  let v'5 ← u32_bump (held, 1)
  held := v'5
  return held

def bumped.valid (input : Int) : Bool := (u32 input).isSome

def bumped.inputs : List Int := [0, 1]

def bumped_never_stops : Prop := ∀ input : Int, bumped.valid input = true → (bumped input).isSome = true

end Bumped
