namespace Columns

def Int.samples : List Int := [0, 1, -1, 2, -2147483648, 2147483647, 255, 254, 256]

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def Lang.upper (n : Int) : Bool := 65 ≤ n && n ≤ 90

def Lang.decimal (n : Int) : List Char := (toString n).toList

def Lang.padded (fill : Char) (side wide : Nat) (text : List Char) : List Char :=
  let room := wide - text.length
  let left := if side = 0 then 0 else if side = 1 then room else room / 2
  List.replicate left fill ++ text ++ List.replicate (room - left) fill

def Lang.zeroPadded (wide : Nat) (text : List Char) : List Char := match text with
  | '-' :: rest => '-' :: padded '0' 1 (wide - 1) rest
  | text => padded '0' 1 wide text

def Lang.inBase (base : Nat) (upper : Bool) (n : Int) : List Char :=
  let digits := Nat.toDigits base n.toNat
  if upper then digits.map Char.toUpper else digits

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.rs columns -/
def columns (input : Int × (List Char)) : Option (List Char) := do
  let n : Int := input.1
  let name : List Char := input.2
  let low : Int := (u8.wrap (Lang.bothBits n 255))
  return (("[".toList) ++ (Lang.zeroPadded 5 (Lang.decimal n)) ++ ("|".toList) ++ (Lang.padded ' ' 1 4 (Lang.decimal n)) ++ ("|".toList) ++ (Lang.padded '-' 0 6 name) ++ ("|".toList) ++ (Lang.padded ' ' 2 5 name) ++ ("|".toList) ++ (Lang.zeroPadded 2 (Lang.inBase 16 false low)) ++ ("|".toList) ++ (Lang.zeroPadded 3 (Lang.decimal low)) ++ ("]".toList))

def columns.valid (input : Int × (List Char)) : Bool := (i32 input.1).isSome

def columns.inputs : List (Int × (List Char)) := [(0, []), (1, ['a', '1'])]

def columns_never_stops : Prop := ∀ input : Int × (List Char), columns.valid input = true → (columns input).isSome = true

end Columns
