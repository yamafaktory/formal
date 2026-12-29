namespace HexAndBack

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 4, 3, 5, 8, 7, 9, 16, 15, 17, 14]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def Lang.eitherBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b - (a &&& b))
  | .negSucc a, .ofNat b => .negSucc (a - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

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

def Lang.bad {α ε : Type} : Result α ε → Option ε
  | .ok _ => none
  | .error x => some x

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def Lang.orBad {α ε : Type} (x : Option α) (e : ε) : Result α ε :=
  match x with
  | some x => .ok x
  | none => .error e

def Lang.placeWhere {α : Type} (xs : List α) (f : α → Bool) : Option Int :=
  (xs.findIdx? f).map Int.ofNat

def Lang.putBack {α : Type} (xs : List α) (at' : Int) (ys : List α) : List α :=
  xs.take at'.toNat ++ ys ++ xs.drop (at'.toNat + ys.length)

def Lang.sameLength {α : Type} (xs ys : List α) : Option (List α) :=
  if xs.length = ys.length then some ys else none

def Lang.sized {α : Type} (size : Nat) (xs : List α) : Lang.Result (List α) Unit :=
  if xs.length = size then .ok xs else .error ()

def Lang.bytesOf (size : Nat) (n : Int) : List Int :=
  (List.range size).reverse.map fun at' => (n / 256 ^ at') % 256

def Lang.ofBytes (xs : List Int) : Int := xs.foldl (fun n x => n * 256 + x) 0

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.bits : Int := 8

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

def u32.bits : Int := 32

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

/-- An error of the code, without its text. -/
inductive Fault where
  | Small
  | Odd (x0 : Int) (x1 : Int)
  deriving DecidableEq, Repr, Inhabited

def Fault.fits : Fault → Bool
  | .Small  => true
  | .Odd y0 y1 => (usize y0).isSome && (u8 y1).isSome

def write_hex (input : (List Int) × (List Int)) : Option ((Lang.Result Int Fault) × (List Int)) := do
  let mut output : List Int := input.2
  let input : List Int := input.1
  let mut «at» : Int := 0
  for v'5 in input do
    let byte : Int := v'5
    for v'6 in [4, 0] do
      let shift : Int := v'6
      let v'8 : (List Int) := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]
      let v'7 ← (Lang.within u8.bits shift)
      let v'9 ← (Lang.item v'8 (usize.wrap (Lang.bothBits (byte >>> (Int.toNat v'7)) 15)))
      let v'10 : (List Int) := output
      let v'11 : Int := «at»
      let v'12 : (Option Int) := (Lang.item v'10 v'11)
      let v'13 : (Lang.Result Int Fault) := (Lang.orBad v'12 Fault.Small)
      if (Lang.isBad v'13) then
        return ((Lang.Result.error (Option.getD (Lang.bad v'13) default)), output)
      let v'14 : Int := (Option.getD (Lang.good v'13) default)
      output := (List.set output (Int.toNat v'11) v'9)
      let v'15 ← (usize («at» + 1))
      «at» := v'15
      pure ()
    pure ()
  return ((Lang.Result.ok «at»), output)

def read_hex (input : (List Int) × (List Int)) : Option ((Lang.Result Int Fault) × (List Int)) := do
  let mut output : List Int := input.2
  let input : List Int := input.1
  let mut left : Int := 0
  for v'20 in (Lang.numbered input) do
    let «at» : Int := v'20.1
    let byte : Int := v'20.2
    let found : (Option Int) := (Lang.placeWhere [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102] (fun (v'21 : Int) => (v'21 == byte)))
    let v'22 : (Lang.Result Int Fault) := (Lang.orBad found (Fault.Odd «at» byte))
    if (Lang.isBad v'22) then
      return ((Lang.Result.error (Option.getD (Lang.bad v'22) default)), output)
    let digit : Int := (u32.wrap (Option.getD (Lang.good v'22) default))
    let v'25 : Int := digit
    let v'23 ← (u32 (4 * (Int.tmod (u32.wrap «at») 8)))
    let v'24 ← (u32 (28 - v'23))
    let v'26 ← (Lang.within u32.bits v'24)
    left := (Lang.eitherBits left (u32.wrap (v'25 * 2 ^ (Int.toNat v'26))))
    if ((Int.tmod «at» 8) == 7) then
      let v'27 ← (usize ((Int.tdiv «at» 2) + 1))
      let «end» : Int := v'27
      if (decide ((Int.ofNat (List.length output)) < «end»)) then
        return ((Lang.Result.error Fault.Small), output)
      let v'28 : (List Int) := output
      let v'29 ← (usize («end» - 4))
      let v'30 : Int := «end»
      let v'31 ← (Lang.cut v'28 v'29 v'30)
      let v'32 : (List Int) := (Lang.bytesOf 4 left)
      let v'33 ← (Lang.cut v'32 0 4)
      let v'34 : (List Int) := v'31
      let v'35 ← (Lang.sameLength v'34 v'33)
      output := (Lang.putBack output v'29 v'35)
      left := 0
      pure ()
    pure ()
  return ((Lang.Result.ok (Int.tdiv (Int.ofNat (List.length input)) 2)), output)

def read_word (input : List Int) : Option Int := do
  let s : List Int := input
  let v'37 ← (Lang.cut s 0 4)
  let v'38 ← Lang.good (Lang.sized 4 v'37)
  return (u32.wrap (Lang.ofBytes v'38))

/-- code: code.rs hex_and_back -/
def hex_and_back (input : (List Int) × Int) : Option ((Lang.Result Int Fault) × (List Int) × Bool × Int) := do
  let size : Int := input.2
  let input : List Int := input.1
  let mut text : (List Int) := (List.replicate (Int.toNat 8) 0)
  let v'4 : (List Int) := input
  let v'2 : (List Int) := text
  let v'1 ← (usize (8 - (Int.tmod size 3)))
  let v'3 ← (Lang.cut v'2 0 v'1)
  let v'16 ← write_hex (v'4, v'3)
  let v'17 : (List Int) := text
  let v'18 ← (usize (8 - (Int.tmod size 3)))
  let v'19 ← (Lang.cut v'17 0 v'18)
  text := (Lang.putBack text 0 v'16.2)
  let written : (Lang.Result Int Fault) := v'16.1
  let mut back : (List Int) := (List.replicate (Int.toNat 4) 0)
  let v'36 ← read_hex (text, back)
  back := v'36.2
  let same : Bool := ((v'36.1 == (Lang.Result.ok 4)) && (back == input))
  let v'42 : (Lang.Result Int Fault) := written
  let v'41 : (List Int) := text
  let v'40 : Bool := same
  let v'39 ← read_word (input)
  return (v'42, v'41, v'40, v'39)

def hex_and_back.valid (input : (List Int) × Int) : Bool := input.1.length == 4 && input.1.all (fun x0 => (u8 x0).isSome) && (usize input.2).isSome

def hex_and_back.inputs : List ((List Int) × Int) := [([0, 0, 0, 0], 0), ([1, 2, 3, 4], 1), ([2, 4, 6, 8], 2), ([3, 6, 9, 12], 3), ([4, 8, 12, 16], 4)]

def hex_and_back_never_stops : Prop := ∀ input : (List Int) × Int, hex_and_back.valid input = true → (hex_and_back input).isSome = true

end HexAndBack
