namespace Marked

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

structure Cell where
  Row : List Int
  Seen : Bool
  deriving DecidableEq, Repr, Inhabited

def Cell.fits (p : Cell) : Bool := p.Row.all (fun x0 => (isize x0).isSome)

/-- code: code.go Marked -/
def Marked (input : (List Int) × Int) : Option (List Cell) := do
  let xs : List Int := input.1
  let «at» : Int := input.2
  let mut cells : (List Cell) := [({ Row := xs, Seen := false } : Cell), ({ Row := [], Seen := false } : Cell)]
  let v'1 : Int := «at»
  let v'2 ← (Lang.item cells v'1)
  cells := (List.set cells (Int.toNat v'1) { v'2 with Seen := true })
  let v'3 : Int := «at»
  let v'4 ← (Lang.item cells v'3)
  cells := (List.set cells (Int.toNat v'3) { v'4 with Row := ([«at»] ++ xs) })
  return cells

def Marked.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (isize x0).isSome) && (isize input.2).isSome

def Marked.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def Marked_never_stops : Prop := ∀ input : (List Int) × Int, Marked.valid input = true → (Marked input).isSome = true

end Marked
