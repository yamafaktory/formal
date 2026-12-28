namespace Check

def Int.samples : List Int := [0, 1, -1, 2, 255, -9223372036854775808, 9223372036854775807, 48, 47, 49, 57, 56, 58, 10, 9, 11]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def i8.wrap (n : Int) : Int := (n - (-128)) % 2 ^ 8 + (-128)

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def isize.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

/-- An error of the code, without its text. -/
inductive Fault where
  | raised
  deriving DecidableEq, Repr, Inhabited

structure Failure where
  At : Int
  Why : Option Fault
  deriving DecidableEq, Repr, Inhabited

def Failure.fits (p : Failure) : Bool := (isize p.At).isSome

def Digit (input : Int) : Option (Int × (Option Fault)) := do
  let c : Int := input
  if ((decide (c < 48)) || (decide (c > 57))) then
    return (0, (some Fault.raised))
  return ((isize.wrap (u8.wrap (c - 48))), none)

def Number (input : List Int) : Option (Int × Int × (Option Fault)) := do
  let s : List Int := input
  let mut n : Int := 0
  let mut read : Int := 0
  let mut err : (Option Fault) := none
  if ((Int.ofNat (List.length s)) == 0) then
    err := (some Fault.raised)
    return (n, read, err)
  for v'1 in (Lang.numbered s) do
    let i : Int := v'1.1
    let c : Int := v'1.2
    let v'2 ← Digit (c)
    let d : Int := v'2.1
    let mut err'3 : (Option Fault) := v'2.2
    if (Option.isSome err'3) then
      return (n, i, (some Fault.raised))
    n := (i8.wrap ((i8.wrap (n * 10)) + (i8.wrap d)))
    read := (isize.wrap (i + 1))
    pure ()
  return (n, read, err)

def Check.run (input : (List Int) × Int) : Option (Option Fault) := do
  let s : List Int := input.1
  let most : Int := input.2
  let v'4 ← Number (s)
  let n : Int := v'4.1
  let err : (Option Fault) := v'4.2.2
  if (Option.isSome err) then
    return err
  let v'5 ← (Lang.item s 0)
  let v'6 ← Digit (v'5)
  let err'7 : (Option Fault) := v'6.2
  if ((Option.isSome err'7) || ((isize.wrap n) == most)) then
    return (some Fault.raised)
  let last : (Option Failure) := none
  if (decide ((isize.wrap n) > most)) then
    return (some Fault.raised)
  return none

/-- code: code.go Check -/
def Check (input : (List Int) × Int) : List (Option Fault) := (Check.run input).toList

def Check.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (isize input.2).isSome

def Check.inputs : List ((List Int) × Int) := [([], 0), ([97, 49], 1)]

def Check_never_stops : Prop := ∀ input : (List Int) × Int, Check.valid input = true → (Check.run input).isSome = true

end Check
