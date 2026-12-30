namespace Told

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 100, 99, 101, 5]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs told -/
def told (input : List Int) : Option ((List Int) × Int) := do
  let items : List Int := input
  let mut out : (List Int) := []
  let mut n : Int := 0
  let v'1 : Int := 3
  let v'2 : Bool := true
  let k : Int := v'1
  let twice : Bool := v'2
  let v'3 ← (usize (n + 1))
  n := v'3
  if twice then
    out := (out ++ [k])
    pure ()
  let v'4 ← (Lang.nonzero k)
  let v'5 ← (u8 (Int.tdiv 100 v'4))
  out := (out ++ [v'5])
  let v'6 : Int := (Int.ofNat (List.length out))
  let first : Int := v'6
  for v'7 in items do
    let item : Int := v'7
    let v'8 : Int := item
    let v'9 : Bool := (decide (item > 1))
    let k : Int := v'8
    let twice : Bool := v'9
    let v'10 ← (usize (n + 1))
    n := v'10
    if twice then
      out := (out ++ [k])
      pure ()
    let v'11 ← (Lang.nonzero k)
    let v'12 ← (u8 (Int.tdiv 100 v'11))
    out := (out ++ [v'12])
    let v'13 : Int := (Int.ofNat (List.length out))
    pure ()
  let v'14 : Int := 4
  let v'15 : Bool := (decide (first > 1))
  let k : Int := v'14
  let twice : Bool := v'15
  let v'16 ← (usize (n + 1))
  n := v'16
  if twice then
    out := (out ++ [k])
    pure ()
  let v'17 ← (Lang.nonzero k)
  let v'18 ← (u8 (Int.tdiv 100 v'17))
  out := (out ++ [v'18])
  let v'19 : Int := (Int.ofNat (List.length out))
  let last : Int := v'19
  out := (out ++ [1])
  let v'21 : (List Int) := out
  let v'20 ← (usize (n + last))
  return (v'21, v'20)

def told.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def told.inputs : List (List Int) := [[0], [1]]

def told_never_stops : Prop := ∀ input : List Int, told.valid input = true → (told input).isSome = true

end Told
