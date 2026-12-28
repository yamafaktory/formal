namespace Table

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 255, 4, 3, 5]

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.decimal (n : Int) : List Char := (toString n).toList

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.repeatedText (text : List Char) (n : Int) : Option (List Char) :=
  if Int.ofNat (Lang.size text) * n ≤ 9223372036854775807 then
    some (if text.isEmpty then [] else (List.replicate n.toNat text).flatten)
  else none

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
    let v'2 : Bool ← if ((decide (x ≥ (-9223372036854775808))) && (decide (x ≤ (-1)))) then
      pure true
    else
      pure false
    if v'2 then
      continue
    held := (held ++ ((Lang.decimal «at») ++ (":".toList) ++ (Lang.decimal x)))
    let v'3 ← Lang.good (Lang.Result.ok () : Lang.Result Unit Unit)
    let v'4 ← (Lang.repeatedText ("-".toList) (usize.wrap (Int.tmod wide 4)))
    held := (held ++ v'4)
    pure ()
  held := (held ++ ([] : List Char) ++ ("\n".toList))
  let v'5 : (Lang.Result Unit Unit) := (Lang.Result.ok () : Lang.Result Unit Unit)
  return held

def table.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (u8 input.2).isSome

def table.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def table_never_stops : Prop := ∀ input : (List Int) × Int, table.valid input = true → (table input).isSome = true

end Table
