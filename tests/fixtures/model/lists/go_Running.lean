namespace Running

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

/-- code: code.go Running -/
def Running (input : List Int) : Option (List Int) := do
  let xs : List Int := input
  let mut sums : (List Int) := (List.replicate (Int.toNat (Int.ofNat (List.length xs))) 0)
  for v'1 in (Lang.numbered xs) do
    let i : Int := v'1.1
    let v'2 ← (Lang.item xs i)
    let v'3 ← (Lang.item sums i)
    sums := (List.set sums (Int.toNat i) v'2)
    if (decide (i > 0)) then
      let v'4 ← (Lang.item sums i)
      let v'5 ← (Lang.item sums (isize.wrap (i - 1)))
      sums := (List.set sums (Int.toNat i) (isize.wrap (v'4 + v'5)))
      pure ()
    pure ()
  return (sums ++ [(Int.ofNat (List.length xs))])

def Running.valid (input : List Int) : Bool := input.all (fun x0 => (isize x0).isSome)

def Running.inputs : List (List Int) := [[0], [1]]

def Running_never_stops : Prop := ∀ input : List Int, Running.valid input = true → (Running input).isSome = true

end Running
