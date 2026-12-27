import FormalLearnDraw

namespace FormalLearn
open FormalFinite

class Shown (α : Type) where
  text : α → String

instance (priority := low) {α : Type} : Shown α := ⟨fun _ => "?"⟩
instance {α : Type} [Repr α] : Shown α := ⟨fun a => (repr a).pretty 1000000000⟩

class Beyond (α : Type) where
  key : Option α

instance (priority := low) {α : Type} : Beyond α := ⟨none⟩
instance : Beyond Nat := ⟨some 1000003⟩
instance : Beyond Int := ⟨some 1000003⟩

abbrev Row := List String × String

class Cells (α : Type) where
  cells : α → List Row

instance (priority := low) {α : Type} [Repr α] : Cells α :=
  ⟨fun a => [([], (repr a).pretty 1000000000)]⟩

def usual (values : List (List Row)) : List Row :=
  (values.eraseDups.foldl (fun (best : List Row × Nat) value =>
    let n := values.count value
    if n > best.2 then (value, n) else best) ([], 0)).1

instance {α β : Type} [Samples α] [Repr α] [Beyond α] [Cells β] : Cells (α → β) :=
  ⟨fun f =>
    let known : List (String × List Row) := Samples.all.map fun a => (reprStr a, Cells.cells (f a))
    let rest := match Beyond.key (α := α) with
      | some a => Cells.cells (f a)
      | none => usual (known.map (·.2))
    let all : List (String × List Row) := known ++ [("_", rest)]
    all.flatMap fun (key, rows) =>
      rows.map fun (keys, value) => (key :: keys, value)⟩

def needed (rows : List Row) : List Row :=
  rows.foldr (fun row kept =>
    let covers := fun (other : Row) => (other.1.zip row.1).all fun (a, b) => a == "_" || a == b
    if (kept.find? covers).any (·.2 == row.2) then kept else row :: kept) []

instance (priority := low) {α β : Type} [Cells (α → β)] : Repr (α → β) where
  reprPrec f prec :=
    let text := match needed (Cells.cells f) with
      | [(keys, value)] => s!"fun {" ".intercalate keys} => {value}"
      | rows => "fun " ++ " ".intercalate (rows.map fun (keys, value) =>
          s!"| {", ".intercalate keys} => {value}")
    Repr.addAppParen text prec

def simplest {σ α : Type} [Shown σ] (found : List (σ × α × σ)) : Option (σ × α × σ) :=
  (found.foldl (fun (best : Option (Nat × σ × α × σ)) one =>
    let n := (Shown.text one.1).length
    match best with
    | some (least, _) => if n < least then some (n, one) else best
    | none => some (n, one)) none).map (·.2)

def breaking {σ α : Type} [Draw σ] [Shown σ] (reached : Array σ) (near most : Nat)
    (step : σ → α → σ) (actions : List α) (invariants : List (String × (σ → Bool)))
    (holds : σ → Bool) : Option (σ × α × σ) := Id.run do
  for changes in [1, 2] do
    let mut found := []
    for i in [0:near] do
      if found.length ≥ most then break
      let some base := reached[i / 8 % reached.size]? | break
      let s := (List.range changes).foldl (fun s k => Draw.vary (mixed (2 * i + k)) s) base
      unless invariants.all (·.2 s) do continue
      if let some a := actions.find? fun a => !holds (step s a) then
        found := (s, a, step s a) :: found
    if let some step := simplest found then return some step
  return none

end FormalLearn
