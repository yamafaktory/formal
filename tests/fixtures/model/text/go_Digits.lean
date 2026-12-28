namespace Digits

def Int.samples : List Int := [0, 1, -1, 2, 255, 48, 47, 49, 57, 56, 58, 10, 9, 11]

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.seek {α : Type} [BEq α] (part : List α) : List α → Nat → Option Nat
  | [], n => if part.isEmpty then some n else none
  | x :: xs, n => if part.isPrefixOf (x :: xs) then some n else seek part xs (n + 1)

def Lang.placeOf {α : Type} [BEq α] (xs part : List α) : Int :=
  match seek part xs 0 with
  | some n => Int.ofNat n
  | none => -1

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- code: code.go Digits -/
def Digits (input : (List Int) × (List Int)) : Option (Int × Bool) := do
  let b : List Int := input.1
  let low : List Int := input.2
  let mut total : Int := 0
  for v'1 in (Lang.numbered b) do
    let i : Int := v'1.1
    let c : Int := v'1.2
    if ((decide (c < 48)) || (decide (c > 57))) then
      return (i, (decide (b < low)))
    total := (isize.wrap ((isize.wrap (total * 10)) + (isize.wrap (u8.wrap (c - 48)))))
    pure ()
  return (total, (decide ((Lang.placeOf low b) > 0)))

def Digits.valid (input : (List Int) × (List Int)) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (u8 x0).isSome)

def Digits.inputs : List ((List Int) × (List Int)) := [([0], []), ([1], [97, 49])]

def Digits_never_stops : Prop := ∀ input : (List Int) × (List Int), Digits.valid input = true → (Digits input).isSome = true

end Digits
