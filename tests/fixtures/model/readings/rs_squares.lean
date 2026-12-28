namespace Squares

def Int.samples : List Int := [0, 1, -1, 2, 255, 10, 9, 11, 50, 49, 51]

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.those {α : Type} (xs : List α) (f : α → Bool) : List α := xs.filter f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

/-- code: code.rs squares -/
def squares (input : Int × Int) : Option (List Int) := do
  let low : Int := input.1
  let high : Int := input.2
  let v'4 : (List Int) := (Lang.range low high)
  let v'3 := fun (v'1 : Int) => do
    let v'2 ← (u32 ((u32.wrap v'1) * (u32.wrap v'1)))
    return v'2
  let v'5 ← (Lang.eachOrStop v'4 v'3)
  return (Lang.those v'5 (fun (v'6 : Int) => (!((decide (v'6 ≥ 10)) && (decide (v'6 ≤ 50))))))

def squares.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def squares.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def squares_never_stops : Prop := ∀ input : Int × Int, squares.valid input = true → (squares input).isSome = true

end Squares
