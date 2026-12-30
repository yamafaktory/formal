namespace WrittenBytes

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 65535, 3, 6, 5, 7, 4]

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.putBack {α : Type} (xs : List α) (at' : Int) (ys : List α) : List α :=
  xs.take at'.toNat ++ ys ++ xs.drop (at'.toNat + ys.length)

def Lang.sameLength {α : Type} (xs ys : List α) : Option (List α) :=
  if xs.length = ys.length then some ys else none

def Lang.bytesOf (size : Nat) (n : Int) : List Int :=
  (List.range size).reverse.map fun at' => (n / 256 ^ at') % 256

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def u16 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 65535 then some n else none

/-- code: code.rs written_bytes -/
def written_bytes (input : Int × Int) : Option ((List Int) × (List Int)) := do
  let n : Int := input.1
  let m : Int := input.2
  let mut out : (List Int) := (List.replicate (Int.toNat 6) 0)
  let v'1 : (List Int) := out
  let v'2 ← (Lang.cut v'1 0 4)
  let v'3 : (List Int) := (Lang.bytesOf 4 n)
  let v'4 : (List Int) := v'2
  let v'5 ← (Lang.sameLength v'4 v'3)
  out := (Lang.putBack out 0 v'5)
  let v'6 : (List Int) := out
  let v'7 : Int := (Int.ofNat (List.length v'6))
  let v'8 ← (Lang.cut v'6 4 v'7)
  let v'9 : (List Int) := (List.reverse (Lang.bytesOf 2 m))
  let v'10 ← (Lang.cut v'9 0 2)
  let v'11 : (List Int) := v'8
  let v'12 ← (Lang.sameLength v'11 v'10)
  out := (Lang.putBack out 4 v'12)
  return (out, (Lang.bytesOf 2 m))

def written_bytes.valid (input : Int × Int) : Bool := (i32 input.1).isSome && (u16 input.2).isSome

def written_bytes.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def written_bytes_never_stops : Prop := ∀ input : Int × Int, written_bytes.valid input = true → (written_bytes input).isSome = true

end WrittenBytes
