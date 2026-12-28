namespace FirstSeen

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 255]

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.mappedOrStop {α β : Type} (x : Option α) (f : α → Option β) : Option (Option β) :=
  match x with
  | some x => (f x).map some
  | none => some none

def Lang.filledOr {α : Type} (x : Option α) (y : α) : Option α := some (x.getD y)

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Task where
  name : List Char
  rank : Int
  after : Option Int
  deriving DecidableEq, Repr, Inhabited

def Task.fits (p : Task) : Bool := (i64 p.rank).isSome && p.after.all (fun x0 => (u8 x0).isSome)

/-- code: code.rs first_seen -/
def first_seen (input : Task × Int) : Option (Int × (Option Int) × Int) := do
  let task : Task := input.1
  let n : Int := input.2
  let mut held : (Option Int) := task.after
  let v'1 : (Option Int) := held
  let v'2 : Int := (Option.getD v'1 n)
  held := (Lang.filledOr v'1 n)
  let first : Int := v'2
  let v'6 : (Option Int) := task.after
  let v'5 := fun (v'3 : Int) => do
    let v'4 ← (usize ((usize.wrap v'3) + (Int.ofNat (Lang.size task.name))))
    return v'4
  let v'7 ← (Lang.mappedOrStop v'6 v'5)
  let length : Int := (Option.getD v'7 (0 : Int))
  return (first, held, length)

def first_seen.valid (input : Task × Int) : Bool := (Task.fits input.1) && (u8 input.2).isSome

def first_seen.inputs : List (Task × Int) := [((Task.mk ([]) (0) (some 0)), 0), ((Task.mk (['a', '1']) (1) (some 1)), 1)]

def first_seen_never_stops : Prop := ∀ input : Task × Int, first_seen.valid input = true → (first_seen input).isSome = true

end FirstSeen
