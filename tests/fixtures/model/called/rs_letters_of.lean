namespace LettersOf

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 255, 16, 15, 17, 97, 96, 98]

def Lang.upper (n : Int) : Bool := 65 ≤ n && n ≤ 90

def Lang.code (c : Char) : Int := Int.ofNat c.toNat

def Lang.toLower (c : Char) : Char := if upper (code c) then Char.ofNat (c.toNat + 32) else c

def Lang.charOf (n : Int) : Option Char :=
  if n < 55296 ∨ 57343 < n ∧ n < 1114112 then some (Char.ofNat n.toNat) else none

def Lang.charAt (n : Int) : Char := Char.ofNat n.toNat

def Lang.digitIn (c base : Int) : Option (Option Int) :=
  if base < 2 ∨ base > 36 then none
  else
    let n := if 48 ≤ c ∧ c ≤ 57 then c - 48 else if 97 ≤ c ∧ c ≤ 122 then c - 87
      else if 65 ≤ c ∧ c ≤ 90 then c - 55 else 99
    some (if n < base then some n else none)

def Lang.isDigitIn (c base : Int) : Option Bool := (digitIn c base).map Option.isSome

def Lang.sameLetter (a b : Char) : Bool := toLower a == toLower b

def Lang.sameByte (a b : Int) : Bool :=
  let low := fun (n : Int) => if 65 ≤ n ∧ n ≤ 90 then n + 32 else n
  low a == low b

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

/-- code: code.rs letters_of -/
def letters_of (input : Char × Int × Int) : Option ((Option Char) × (Option Int) × (List Bool) × Char) := do
  let c : Char := input.1
  let n : Int := input.2.1
  let b : Int := input.2.2
  let v'2 : (Option Char) := (Lang.charOf n)
  let v'1 ← (Lang.digitIn (Lang.code c) n)
  let v'3 ← (Lang.isDigitIn (Lang.code c) 16)
  return (v'2, v'1, [v'3, (Lang.sameLetter c 'A'), (Lang.sameByte b 97)], (Lang.charAt b))

def letters_of.valid (input : Char × Int × Int) : Bool := (u32 input.2.1).isSome && (u8 input.2.2).isSome

def letters_of.inputs : List (Char × Int × Int) := [('a', 0, 0), ('1', 1, 1)]

def letters_of_never_stops : Prop := ∀ input : Char × Int × Int, letters_of.valid input = true → (letters_of input).isSome = true

end LettersOf
