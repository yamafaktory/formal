namespace CheckedName

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 255, 18446744073709551615]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.decimal (n : Int) : List Char := (toString n).toList

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure Task where
  name : List Char
  rank : Int
  after : Option Int
  deriving DecidableEq, Repr, Inhabited

def Task.fits (p : Task) : Bool := (i64 p.rank).isSome && p.after.all (fun x0 => (u8 x0).isSome)

/-- An error of the code, without its text. -/
inductive Fault where
  | Missing (x0 : List Char)
  | TooLong (size : Int)
  deriving DecidableEq, Repr, Inhabited

def Fault.fits : Fault → Bool
  | .Missing y0 => true
  | .TooLong y0 => (usize y0).isSome

/-- code: code.rs checked_name -/
def checked_name (input : Task × Int) : Option (Lang.Result (List Char) Fault) := do
  let task : Task := input.1
  let most : Int := input.2
  if (List.isEmpty task.name) then
    return (Lang.Result.error (Fault.Missing (Lang.decimal task.rank)))
  let size : Int := (Int.ofNat (Lang.size task.name))
  if (decide (size > most)) then
    return (Lang.Result.error (Fault.TooLong size))
  return (Lang.Result.ok task.name)

def checked_name.valid (input : Task × Int) : Bool := (Task.fits input.1) && (usize input.2).isSome

def checked_name.inputs : List (Task × Int) := [((Task.mk ([]) (0) (some 0)), 0), ((Task.mk (['a', '1']) (1) (some 1)), 1)]

def checked_name_never_stops : Prop := ∀ input : Task × Int, checked_name.valid input = true → (checked_name input).isSome = true

end CheckedName
