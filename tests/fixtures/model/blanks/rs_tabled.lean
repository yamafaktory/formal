namespace Tabled

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 9, 8, 10, 5, 4, 6, 3, 7]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def Lang.mappedOr {α β : Type} (x : Option α) (y : β) (f : α → β) : β := (x.map f).getD y

def Lang.mappedElseOrStop {α β : Type} (x : Option α) (g : Unit → Option β) (f : α → Option β) :
    Option β :=
  match x with
  | some x => f x
  | none => g ()

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Cell (V : Type) where
  key : Int
  value : V
  deriving DecidableEq, Repr, Inhabited

def Cell.fits {V : Type} (fitsV : V → Bool) (p : Cell V) : Bool := (u32 p.key).isSome && (fitsV p.value)

structure Table (V : Type) where
  used : Int
  fill : Int
  mask : Int
  cells : Option (List (Cell V))
  deriving DecidableEq, Repr, Inhabited

def Table.fits {V : Type} (fitsV : V → Bool) (p : Table V) : Bool := (i32 p.used).isSome && (i32 p.fill).isSome && (i32 p.mask).isSome && p.cells.all (fun x0 => x0.all (fun x1 => (Cell.fits (fun x2 => (fitsV x2)) x1)))

def Table_seek'2 (input : (Table Int) × Int) : Option Int := do
  let self : Table Int := input.1
  let key : Int := input.2
  let mut i : Int := (Lang.bothBits (usize.wrap key) (usize.wrap self.mask))
  let v'3 ← self.cells
  let cells : (List (Cell Int)) := v'3
  for v'4 in (Lang.range 0 9) do
    let v'5 ← (Lang.item cells i)
    let v'7 ← if (!(v'5.value == (0 : Int))) then
      let v'6 ← (Lang.item cells i)
      pure (v'6.key == key)
    else
      pure true
    if v'7 then
      return i
    let v'8 ← (usize (i * 5))
    let v'9 ← (usize (v'8 + (usize.wrap key)))
    let v'10 ← (usize (v'9 + 1))
    i := (Lang.bothBits v'10 (usize.wrap self.mask))
    pure ()
  return i

def Table_read_at'1 (input : (Table Int) × Int) : Option Int := do
  let self : Table Int := input.1
  let key : Int := input.2
  let v'14 : (Option (List (Cell Int))) := self.cells
  let v'13 := fun (v'2 : (List (Cell Int))) => do
    let v'11 ← Table_seek'2 (self, key)
    let v'12 ← (Lang.item v'2 v'11)
    return v'12.value
  let v'15 ← (Lang.mappedElseOrStop v'14 (fun (_ : Unit) => some ((fun (_ : Unit) => (0 : Int)) ())) v'13)
  return v'15

def Table_allot'4 (input : Table Int) : Option (Table Int) := do
  let mut self : Table Int := input
  let v'22 ← (i32 (4 - 1))
  self := { self with mask := v'22 }
  self := { self with cells := (some (List.replicate (Int.toNat 4) (⟨0, 0⟩ : (Cell Int)))) }
  return self

def Table_write_at'3 (input : (Table Int) × Int × Int) : Option (Table Int) := do
  let mut self : Table Int := input.1
  let key : Int := input.2.1
  let value : Int := input.2.2
  if (Option.isNone self.cells) then
    let v'23 ← Table_allot'4 (self)
    self := v'23
    pure ()
  let v'24 ← Table_seek'2 (self, key)
  let i : Int := v'24
  let v'25 ← self.cells
  let v'26 ← (Lang.item v'25 i)
  if (v'26.value == (0 : Int)) then
    let v'27 ← (i32 (self.fill + 1))
    self := { self with fill := v'27 }
    let v'28 ← (i32 (self.used + 1))
    self := { self with used := v'28 }
    pure ()
  let v'29 : (Option (List (Cell Int))) := self.cells
  let v'30 ← v'29
  let v'31 ← (Lang.item v'30 i)
  let v'32 : (Cell Int) := v'31
  let mut cell : (Cell Int) := v'32
  cell := { cell with key := key }
  self := { self with cells := (some (List.set v'30 (Int.toNat i) cell)) }
  cell := { cell with value := value }
  self := { self with cells := (some (List.set v'30 (Int.toNat i) cell)) }
  return self

def Table_renew'5 (input : Table Int) : Option (Int × (Table Int)) := do
  let mut self : Table Int := input
  let v'34 : (List (Cell Int)) := (List.replicate (Int.toNat 8) (⟨0, 0⟩ : (Cell Int)))
  let v'35 : (Option (List (Cell Int))) := self.cells
  let v'36 ← v'35
  let v'37 : (List (Cell Int)) := v'36
  let v'38 : (Option (List (Cell Int))) := self.cells
  let v'39 ← v'38
  self := { self with cells := (some v'34) }
  let old : (List (Cell Int)) := v'37
  self := { self with mask := 7 }
  for v'40 in old do
    let cell : (Cell Int) := v'40
    if (cell.value != (0 : Int)) then
      let v'41 ← Table_seek'2 (self, cell.key)
      let i : Int := v'41
      let v'42 : (Option (List (Cell Int))) := self.cells
      let v'43 ← v'42
      let v'44 ← (Lang.item v'43 i)
      let v'45 : (Cell Int) := v'44
      let mut new : (Cell Int) := v'45
      new := { new with key := cell.key }
      self := { self with cells := (some (List.set v'43 (Int.toNat i) new)) }
      new := { new with value := cell.value }
      self := { self with cells := (some (List.set v'43 (Int.toNat i) new)) }
      let v'46 ← (i32 (self.used - 1))
      self := { self with used := v'46 }
      pure ()
    pure ()
  return ((Lang.mappedOr self.cells 0 (fun (v'47 : (List (Cell Int))) => (Int.ofNat (List.length v'47)))), self)

def Table_default'6 (input : Unit) : Option (Table Int) := do
  return ({ used := 0, fill := 0, mask := (-1), cells := none } : (Table Int))

/-- code: code.rs tabled -/
def tabled (input : (List Int) × Int) : Option (Int × Int × Int × Int) := do
  let keys : List Int := input.1
  let asked : Int := input.2
  let v'1 ← Table_default'6 ()
  let mut table : (Table Int) := v'1
  let v'16 ← Table_read_at'1 (table, asked)
  let before : Int := v'16
  for v'17 in (Lang.numbered keys) do
    let «at» : Int := v'17.1
    let key : Int := v'17.2
    let v'21 : (Table Int) := table
    let v'20 : Int := key
    let v'18 ← (u8 ((u8.wrap «at») + before))
    let v'19 ← (u8 (v'18 + 1))
    let v'33 ← Table_write_at'3 (v'21, v'20, v'19)
    table := v'33
    pure ()
  let v'48 ← Table_renew'5 (table)
  table := v'48.2
  let size : Int := v'48.1
  let v'49 ← Table_read_at'1 (table, asked)
  return (v'49, table.used, table.fill, size)

def tabled.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u32 x0).isSome) && (u32 input.2).isSome

def tabled.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def tabled_never_stops : Prop := ∀ input : (List Int) × Int, tabled.valid input = true → (tabled input).isSome = true

end Tabled
