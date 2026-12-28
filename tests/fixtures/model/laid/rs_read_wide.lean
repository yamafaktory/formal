namespace ReadWide

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 8, 7, 9]

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.sized {α : Type} (size : Nat) (xs : List α) : Lang.Result (List α) Unit :=
  if xs.length = size then .ok xs else .error ()

def Lang.ofBytes (xs : List Int) : Int := xs.foldl (fun n x => n * 256 + x) 0

def i16.wrap (n : Int) : Int := (n - (-32768)) % 2 ^ 16 + (-32768)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u64.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- code: code.rs read_wide -/
def read_wide (input : List Int) : Option (Int × Int) := do
  let items : List Int := input
  let v'1 ← (Lang.cut items 1 3)
  let v'2 ← Lang.good (Lang.sized 2 v'1)
  let small : (List Int) := v'2
  let v'3 ← (Lang.cut items 0 8)
  let v'4 ← Lang.good (Lang.sized 8 v'3)
  return ((u64.wrap (Lang.ofBytes v'4)), (i16.wrap (Lang.ofBytes (List.reverse small))))

def read_wide.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def read_wide.inputs : List (List Int) := [[0], [1]]

def read_wide_never_stops : Prop := ∀ input : List Int, read_wide.valid input = true → (read_wide input).isSome = true

end ReadWide
