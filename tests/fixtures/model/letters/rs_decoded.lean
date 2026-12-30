import Formal.Unicode

namespace Decoded

def Int.samples : List Int := [0, 1, -1, 2, 18446744073709551615, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.utf8 (text : List Char) : List Int :=
  text.flatMap fun c =>
    let n := c.toNat
    let last (k : Nat) : Int := Int.ofNat (128 + n / 64 ^ k % 64)
    if n < 128 then [Int.ofNat n]
    else if n < 2048 then [Int.ofNat (192 + n / 64), last 0]
    else if n < 65536 then [Int.ofNat (224 + n / 4096), last 1, last 0]
    else [Int.ofNat (240 + n / 262144), last 2, last 1, last 0]

def Lang.glyph (n : Int) (bytes : List Int) : Option Char :=
  let c := Char.ofNat n.toNat
  if utf8 [c] = bytes then some c else none

def Lang.glyphs : List Int → Option (List Char)
  | [] => some []
  | a :: rest =>
    if a < 128 then do return (← glyph a [a]) :: (← glyphs rest)
    else match rest with
    | [] => none
    | b :: rest =>
      if a < 224 then do return (← glyph ((a - 192) * 64 + (b - 128)) [a, b]) :: (← glyphs rest)
      else match rest with
      | [] => none
      | c :: rest =>
        let three := ((a - 224) * 64 + (b - 128)) * 64 + (c - 128)
        if a < 240 then do return (← glyph three [a, b, c]) :: (← glyphs rest)
        else match rest with
        | [] => none
        | d :: rest => do
          let four := (((a - 240) * 64 + (b - 128)) * 64 + (c - 128)) * 64 + (d - 128)
          return (← glyph four [a, b, c, d]) :: (← glyphs rest)

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.isGood {α ε : Type} (r : Result α ε) : Bool := (good r).isSome

def Lang.fromUtf8 (bytes : List Int) : Lang.Result (List Char) Unit :=
  match glyphs bytes with
  | some text => .ok text
  | none => .error ()

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs decoded -/
def decoded (input : (List Char) × Int × Int) : Option (Lang.Result (List Char) Int) := do
  let text : List Char := input.1
  let «at» : Int := input.2.1
  let byte : Int := input.2.2
  let mut bytes : (List Int) := (Lang.utf8 text)
  if (decide («at» < (Int.ofNat (List.length bytes)))) then
    let v'1 : Int := «at»
    let v'2 ← (Lang.item bytes v'1)
    bytes := (List.set bytes (Int.toNat v'1) byte)
    pure ()
  let v'3 : (Lang.Result (List Char) Unit) := (Lang.fromUtf8 bytes)
  let v'5 : (Lang.Result (List Char) Int) ← if (Lang.isGood v'3) then
    let text'4 : (List Char) := (Option.getD (Lang.good v'3) default)
    pure (Lang.Result.ok (Formal.Unicode.upper text'4))
  else
    pure (Lang.Result.error (Int.ofNat (List.length bytes)))
  return v'5

def decoded.valid (input : (List Char) × Int × Int) : Bool := (usize input.2.1).isSome && (u8 input.2.2).isSome

def decoded.inputs : List ((List Char) × Int × Int) := [([], 0, 0), (['a', '1'], 1, 1)]

def decoded_never_stops : Prop := ∀ input : (List Char) × Int × Int, decoded.valid input = true → (decoded input).isSome = true

end Decoded
