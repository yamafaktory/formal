namespace SharedOut

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def shared_out.run (input : List Int) : Option (Option Int) := do
  let items : List Int := input
  let mut n : Int := 0
  let mut v'1 : (Option Int) := none
  for v'2 in items do
    let item : Int := v'2
    let v'3 ← (u8 (n + 1))
    n := v'3
    let v'4 ← (Lang.nonzero n)
    let v'5 ← (u8 (Int.tdiv item v'4))
    let v'6 : Int := v'5
    let item : Int := v'6
    let v'7 : Bool := (decide (item > 2))
    if (!v'7) then
      continue
    v'1 := (some v'6)
    break
    pure ()
  return v'1

/-- code: code.rs shared_out -/
def shared_out (input : List Int) : List (Option Int) := (shared_out.run input).toList

def shared_out.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def shared_out.inputs : List (List Int) := [[0], [1]]

def shared_out_never_stops : Prop := ∀ input : List Int, shared_out.valid input = true → (shared_out.run input).isSome = true

end SharedOut
