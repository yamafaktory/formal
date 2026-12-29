namespace Ranked

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 255]

def Lang.sortedBy {α : Type} (xs : List α) (f : α → Int) : List α :=
  xs.mergeSort fun a b => decide (f a ≤ f b)

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Task where
  name : List Char
  rank : Int
  after : Option Int
  deriving DecidableEq, Repr, Inhabited

def Task.fits (p : Task) : Bool := (i64 p.rank).isSome && p.after.all (fun x0 => (u8 x0).isSome)

/-- code: code.rs ranked -/
def ranked (input : List Task) : Option (List Task) := do
  let tasks : List Task := input
  let mut sorted : (List Task) := tasks
  let v'1 : (List Task) := sorted
  let v'2 : Unit := ()
  let v'3 : (List Task) := v'1
  sorted := (Lang.sortedBy v'3 (fun (v'4 : Task) => v'4.rank))
  return sorted

def ranked.valid (input : List Task) : Bool := input.all (fun x0 => (Task.fits x0))

def ranked.inputs : List (List Task) := [[(Task.mk ([]) (0) (some 0))], [(Task.mk (['a', '1']) (1) (some 1))]]

def ranked_never_stops : Prop := ∀ input : List Task, ranked.valid input = true → (ranked input).isSome = true

end Ranked
