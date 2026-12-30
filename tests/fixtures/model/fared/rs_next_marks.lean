namespace NextMarks

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Mark where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Mark.fits (p : Mark) : Bool := (u8 p.x0).isSome

def Mark_next (input : Mark) : Option Int := do
  let self : Mark := input
  let v'1 ← (u8 (self.x0 + 1))
  return v'1

/-- code: code.rs next_marks -/
def next_marks (input : List Mark) : Option (List Int) := do
  let items : List Mark := input
  let v'3 ← (Lang.eachOrStop items (fun (v'2 : Mark) => Mark_next (v'2)))
  return v'3

def next_marks.valid (input : List Mark) : Bool := input.all (fun x0 => (Mark.fits x0))

def next_marks.inputs : List (List Mark) := [[(Mark.mk (0))], [(Mark.mk (1))]]

def next_marks_never_stops : Prop := ∀ input : List Mark, next_marks.valid input = true → (next_marks input).isSome = true

end NextMarks
