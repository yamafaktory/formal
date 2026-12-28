namespace Table

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 255, 4, 3, 5]

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.decimal (n : Int) : List Char := (toString n).toList

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.repeated {α : Type} (xs : List α) (n : Int) : List α :=
  (List.replicate n.toNat xs).flatten

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- code: code.rs table -/
def table (input : (List Int) × Int) : Option (List Char) := do
  let xs : List Int := input.1
  let wide : Int := input.2
  let mut held : (List Char) := []
  for v'1 in (Lang.numbered xs) do
    let «at» : Int := v'1.1
    let x : Int := v'1.2
    let v'2 ← if ((decide (x ≥ (-9223372036854775808))) && (decide (x ≤ (-1)))) then
      pure true
    else
      pure false
    if v'2 then
      continue
    held := (held ++ ((Lang.decimal «at») ++ (":".toList) ++ (Lang.decimal x)))
    let v'3 ← Lang.good (Lang.Result.ok () : Lang.Result Unit Unit)
    let v'5 : (List Char) := ("-".toList)
    let v'4 ← (u8 (Int.tdiv wide 4))
    held := (held ++ (Lang.repeated v'5 (usize.wrap (Int.tmod wide 4))))
    pure ()
  held := (held ++ ([] : List Char) ++ ("\n".toList))
  let v'6 : (Lang.Result Unit Unit) := (Lang.Result.ok () : Lang.Result Unit Unit)
  return held

def table.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (u8 input.2).isSome

def table.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def table_never_stops : Prop := ∀ input : (List Int) × Int, table.valid input = true → (table input).isSome = true

end Table
