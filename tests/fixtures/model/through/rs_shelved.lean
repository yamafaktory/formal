namespace Shelved

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4, 250, 249, 251, 9, 8, 10]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.inOrder {α : Type} [Ord α] (xs : List α) : Bool :=
  (xs.zip (xs.drop 1)).all fun (x, y) => compare x y == .lt

def Lang.withEntry {κ ν : Type} [Ord κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (l, w) :: rest, k, v => match compare k l with
    | .lt => (k, v) :: (l, w) :: rest
    | .eq => (l, v) :: rest
    | .gt => (l, w) :: withEntry rest k v

def Lang.lookup {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : Option ν := xs.lookup k

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

structure Shelf where
  rows : List (List Int)
  top : Option Int
  counts : List (Int × Int)
  deriving DecidableEq, Repr, Inhabited

def Shelf.fits (p : Shelf) : Bool := p.rows.all (fun x0 => x0.all (fun x1 => (u8 x1).isSome)) && p.top.all (fun x0 => (u8 x0).isSome) && (Lang.inOrder (p.counts.map (·.1))) && p.counts.all (fun x0 => (u8 x0.1).isSome && (u8 x0.2).isSome)

def Shelf_stack (input : Shelf × Int) : Option (Int × Shelf) := do
  let mut self : Shelf := input.1
  let item : Int := input.2
  let v'2 : (List (List Int)) := self.rows
  let v'3 : (Option (List Int)) := (List.getLast? v'2)
  let v'4 ← if (Option.isSome v'3) then
    let mut row : (List Int) := (Option.getD v'3 default)
    pure (decide ((Int.ofNat (List.length row)) < 2))
  else
    pure false
  if v'4 then
    let mut row : (List Int) := (Option.getD v'3 default)
    row := (row ++ [item])
    self := { self with rows := (List.set self.rows (Int.toNat ((Int.ofNat (List.length v'2)) - 1)) row) }
    pure ()
  else
    self := { self with rows := (self.rows ++ [[item]]) }
    pure ()
  let v'5 : (Option Int) := self.top
  if (Option.isSome v'5) then
    let mut top : Int := (Option.getD v'5 default)
    let v'6 ← (u8 (top + item))
    top := v'6
    self := { self with top := (some top) }
    pure ()
  let v'7 : Int := (u8.wrap (Int.ofNat (List.length self.counts)))
  let v'8 : Int := item
  let v'9 : (Option Int) := (Lang.lookup self.counts v'8)
  let v'10 : Int := (Option.getD v'9 3)
  self := { self with counts := (Lang.withEntry self.counts v'8 v'10) }
  let v'11 ← (u8 (v'10 + v'7))
  self := { self with counts := (Lang.withEntry self.counts v'8 v'11) }
  return ((Int.ofNat (List.length self.rows)), self)

def bump (input : Int) : Option Int := do
  let mut n : Int := input
  let v'20 ← (Lang.nonzero n)
  let v'21 ← (u8 (Int.tdiv 250 v'20))
  n := v'21
  return n

def Shelf_halve (input : Shelf) : Option Shelf := do
  let mut self : Shelf := input
  for v'13 in (Lang.range 0 (Int.ofNat (List.length self.rows))) do
    let v'14 ← (Lang.item self.rows v'13)
    let v'15 : (Int × (List Int)) := (v'13, v'14)
    let «at» : Int := v'15.1
    let mut row : (List Int) := v'15.2
    if («at» == 1) then
      continue
    for v'16 in (Lang.range 0 (Int.ofNat (List.length row))) do
      let v'17 ← (Lang.item row v'16)
      let mut item : Int := v'17
      item := (Int.tdiv item 2)
      row := (List.set row (Int.toNat v'16) item)
      self := { self with rows := (List.set self.rows (Int.toNat v'13) row) }
      if (item == 0) then
        break
      pure ()
    row := (row ++ [(u8.wrap «at»)])
    self := { self with rows := (List.set self.rows (Int.toNat v'13) row) }
    pure ()
  let v'18 : (Option Int) := self.top
  let v'19 : (Option Int) := v'18
  if (Option.isSome v'19) then
    let mut top : Int := (Option.getD v'19 default)
    let v'22 ← bump (top)
    top := v'22
    self := { self with top := (some top) }
    pure ()
  let v'23 : (List (Int × Int)) := self.counts
  let v'24 : Int := 1
  let v'25 : (Option Int) := (Lang.lookup v'23 v'24)
  if (Option.isSome v'25) then
    let mut count : Int := (Option.getD v'25 default)
    count := 9
    self := { self with counts := (Lang.withEntry self.counts v'24 count) }
    pure ()
  return self

/-- code: code.rs shelved -/
def shelved (input : (List Int) × (Option Int)) : Option ((List (List Int)) × (Option Int) × (List (Int × Int))) := do
  let items : List Int := input.1
  let top : Option Int := input.2
  let mut shelf : Shelf := ({ rows := [], top := top, counts := [] } : Shelf)
  for v'1 in items do
    let item : Int := v'1
    let v'12 ← Shelf_stack (shelf, item)
    shelf := v'12.2
    pure ()
  let v'26 ← Shelf_halve (shelf)
  shelf := v'26
  return (shelf.rows, shelf.top, shelf.counts)

def shelved.valid (input : (List Int) × (Option Int)) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && input.2.all (fun x0 => (u8 x0).isSome)

def shelved.inputs : List ((List Int) × (Option Int)) := [([0], some 0), ([1], some 1)]

def shelved_never_stops : Prop := ∀ input : (List Int) × (Option Int), shelved.valid input = true → (shelved input).isSome = true

end Shelved
