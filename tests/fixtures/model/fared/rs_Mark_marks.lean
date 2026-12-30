namespace MarkMarks

def Int.samples : List Int := [0, 1, -1, 2, 255, 3]

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Mark where
  x0 : Int
  deriving DecidableEq, Repr, Inhabited

def Mark.fits (p : Mark) : Bool := (u8 p.x0).isSome

def Mark_halved (input : Int) : Option Mark := do
  let n : Int := input
  return ({ x0 := (Int.tdiv n 2) } : Mark)

/-- code: code.rs Mark.marks -/
def Mark_marks (input : List Int) : Option ((List Mark) × (List Mark)) := do
  let items : List Int := input
  let v'2 ← (Lang.eachOrStop items (fun (v'1 : Int) => Mark_halved (v'1)))
  return (v'2, (Lang.each items (fun (v'3 : Int) => ({ x0 := v'3 } : Mark))))

def Mark_marks.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def Mark_marks.inputs : List (List Int) := [[0], [1]]

def Mark_marks_never_stops : Prop := ∀ input : List Int, Mark_marks.valid input = true → (Mark_marks input).isSome = true

end MarkMarks
