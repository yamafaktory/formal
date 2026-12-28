namespace Paired

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3]

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.digit (n : Int) : Bool := 48 ≤ n && n ≤ 57

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def Lang.skip {α : Type} (xs : List α) (n : Int) : List α := xs.drop n.toNat

def Lang.placed (text : List Char) : List (Int × Char) :=
  text.zipIdx.map fun (c, i) => (Int.ofNat (size (text.take i)), c)

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def even (input : Int) : Option Bool := do
  let n : Int := input
  let v'2 ← (i64 (Int.tdiv n 2))
  return ((Int.tmod n 2) == 0)

/-- code: code.rs paired -/
def paired (input : (List Int) × Int) : Option Int := do
  let xs : List Int := input.1
  let k : Int := input.2
  let mut sum : Int := 0
  for v'1 in (Lang.numbered (List.zip xs (Lang.skip xs 1))) do
    let «at» : Int := v'1.1
    let x : Int := v'1.2.1
    let y : Int := v'1.2.2
    let v'4 ← if (decide («at» > 2)) then
      let v'3 ← even (x)
      pure v'3
    else
      pure false
    if v'4 then
      let v'5 ← (i64 (x * k))
      let v'6 ← (i64 (sum + v'5))
      sum := v'6
      pure ()
    let v'7 ← (i64 (sum - y))
    sum := v'7
    pure ()
  for v'8 in (Lang.placed ("a1b22".toList)) do
    let c : Char := v'8.2
    let v'9 ← (i64 (sum + (if (Lang.digit (Lang.code c)) then 1 else 0)))
    sum := v'9
    pure ()
  return sum

def paired.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def paired.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def paired_never_stops : Prop := ∀ input : (List Int) × Int, paired.valid input = true → (paired input).isSome = true

end Paired
