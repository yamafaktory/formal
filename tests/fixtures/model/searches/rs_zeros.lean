namespace Zeros

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 255, 65535]

def Lang.zerosBefore8 (n : Int) : Int :=
  if n = 0 then 8 else 7 - Int.ofNat (Nat.log2 n.toNat)

def Lang.zerosAfter16 (n : Int) : Int :=
  if n = 0 then 16 else Int.ofNat (Nat.log2 (Nat.gcd n.toNat (2 ^ 16)))

def Lang.zerosBefore32 (n : Int) : Int :=
  if n = 0 then 32 else 31 - Int.ofNat (Nat.log2 n.toNat)

def Lang.zerosAfter32 (n : Int) : Int :=
  if n = 0 then 32 else Int.ofNat (Nat.log2 (Nat.gcd n.toNat (2 ^ 32)))

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u16 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 65535 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

/-- code: code.rs zeros -/
def zeros (input : Int × Int × Int) : Option (Int × Int × Int × Int) := do
  let n : Int := input.1
  let m : Int := input.2.1
  let w : Int := input.2.2
  return ((Lang.zerosBefore32 n), (Lang.zerosAfter32 n), (Lang.zerosBefore8 m), (Lang.zerosAfter16 w))

def zeros.valid (input : Int × Int × Int) : Bool := (u32 input.1).isSome && (u8 input.2.1).isSome && (u16 input.2.2).isSome

def zeros.inputs : List (Int × Int × Int) := [(0, 0, 0), (1, 1, 1)]

def zeros_never_stops : Prop := ∀ input : Int × Int × Int, zeros.valid input = true → (zeros input).isSome = true

end Zeros
