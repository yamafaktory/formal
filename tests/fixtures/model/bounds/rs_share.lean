namespace Share

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 7, 6, 8]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

/-- code: code.rs share -/
def share (input : Int × Int) : Option Int := do
  let total : Int := input.1
  let parts : Int := input.2
  if (!(decide (parts > 0))) then
    none
  if (!(total != 7)) then
    none
  let v'1 ← (Lang.nonzero parts)
  let v'2 ← (u32 (Int.tdiv total v'1))
  let each : Int := v'2
  if (!(decide (each ≤ total))) then
    none
  let v'3 ← (u32 (each * parts))
  if (!(v'3 == total)) then
    none
  return each

def share.valid (input : Int × Int) : Bool := (u32 input.1).isSome && (u32 input.2).isSome

def share.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def share_never_stops : Prop := ∀ input : Int × Int, share.valid input = true → (share input).isSome = true

end Share
