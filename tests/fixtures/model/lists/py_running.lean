namespace Running

def Int.samples : List Int := [0, 1, -1, 2]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

/-- code: code.py running -/
def running (input : List Int) : Option (List Int) := do
  let xs : List Int := input
  let mut sums : (List Int) := [0]
  for v'1 in xs do
    let x : Int := v'1
    let v'2 ← (Lang.item sums (if (-1) < 0 then (-1) + Int.ofNat (List.length sums) else (-1)))
    sums := (sums ++ [(v'2 + x)])
    pure ()
  let v'3 : Int := (if 0 < 0 then 0 + Int.ofNat (List.length sums) else 0)
  let v'4 ← (Lang.item sums v'3)
  sums := (List.set sums (Int.toNat v'3) (Int.ofNat (List.length xs)))
  return sums

def running.inputs : List (List Int) := [[0], [1]]

def running_never_stops : Prop := ∀ input : List Int, (running input).isSome = true

end Running
