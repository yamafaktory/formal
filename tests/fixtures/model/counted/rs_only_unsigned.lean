namespace OnlyUnsigned

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5]

def Lang.power (a b : Int) : Option Int :=
  if b < 0 then none
  else if a = 0 ∨ a = 1 then some (if b = 0 then 1 else a)
  else if a = -1 then some (if b % 2 = 0 then 1 else -1)
  else if b > 128 then none
  else some (a ^ b.toNat)

def Lang.isPowerOfTwo (n : Int) : Bool := n > 0 && n == 2 ^ Nat.log2 n.toNat

def Lang.nextPower (high n : Int) : Option Int :=
  let power := if n ≤ 1 then 1 else 2 ^ (Nat.log2 (n - 1).toNat + 1)
  if power ≤ high then some power else none

def Lang.divCeil (a b : Int) : Option Int := if b = 0 then none else some ((a + b - 1) / b)

def Lang.nextMultiple (high a b : Int) : Option Int :=
  if b = 0 then none
  else
    let n := (a + b - 1) / b * b
    if n ≤ high then some n else none

def Lang.isMultiple (a b : Int) : Bool := if b = 0 then a == 0 else a % b == 0

def Lang.middle (a b : Int) : Int := Int.tdiv (a + b) 2

def i8 (n : Int) : Option Int := if (-128) ≤ n ∧ n ≤ 127 then some n else none

def i8.wrap (n : Int) : Int := (n - (-128)) % 2 ^ 8 + (-128)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.rs only_unsigned -/
def only_unsigned (input : Int × Int × Int) : Option (Int × (Option Int) × Bool × Bool × Int) := do
  let kind : Int := input.1
  let a : Int := input.2.1
  let b : Int := input.2.2
  let v'1 : Int := (Int.tmod kind 4)
  let v'8 : Int ← if (v'1 == 0) then
    let v'2 ← (Lang.divCeil a b)
    pure v'2
  else
    let v'7 : Int ← if (v'1 == 1) then
      let v'3 ← (Lang.nextMultiple 255 a b)
      pure v'3
    else
      let v'6 : Int ← if (v'1 == 2) then
        let v'4 ← (Lang.nextPower 255 a)
        pure v'4
      else
        let v'5 ← (i8 (Int.ofNat (Int.natAbs (i8.wrap a))))
        pure (u8.wrap v'5)
      pure v'6
    pure v'7
  let one : Int := v'8
  return (one, (Lang.nextPower 255 a), (Lang.isPowerOfTwo a), (Lang.isMultiple a b), (Lang.middle a b))

def only_unsigned.valid (input : Int × Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2.1).isSome && (u8 input.2.2).isSome

def only_unsigned.inputs : List (Int × Int × Int) := [(0, 0, 0), (1, 1, 1)]

def only_unsigned_never_stops : Prop := ∀ input : Int × Int × Int, only_unsigned.valid input = true → (only_unsigned input).isSome = true

end OnlyUnsigned
