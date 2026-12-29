namespace ShelfThroughMut

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 9, 8, 10]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

structure Item where
  id : Int
  count : Int
  deriving DecidableEq, Repr, Inhabited

def Item.fits (p : Item) : Bool := (u8 p.id).isSome && (u8 p.count).isSome

structure Shelf where
  size : Int
  bytes : List Int
  items : List Item
  best : Option Int
  deriving DecidableEq, Repr, Inhabited

def Shelf.fits (p : Shelf) : Bool := (u8 p.size).isSome && p.bytes.all (fun x0 => (u8 x0).isSome) && p.items.all (fun x0 => (Item.fits x0)) && p.best.all (fun x0 => (u8 x0).isSome)

def Shelf_byte_mut (input : Shelf × Int) : Option ((Option Int) × Shelf) := do
  let mut self : Shelf := input.1
  let «at» : Int := input.2
  return ((Lang.item self.bytes «at»), self)

/-- code: code.rs Shelf.through_mut
Its answer can refer to a value that it changes, and the model gives that value as it is when the function returns. -/
def Shelf_through_mut (input : Shelf × Int) : Option ((Option Int) × Shelf) := do
  let mut self : Shelf := input.1
  let «at» : Int := input.2
  self := { self with size := 9 }
  let v'1 ← Shelf_byte_mut (self, «at»)
  self := v'1.2
  return (v'1.1, self)

def Shelf_through_mut.valid (input : Shelf × Int) : Bool := (Shelf.fits input.1) && (usize input.2).isSome

def Shelf_through_mut.inputs : List (Shelf × Int) := [((Shelf.mk (0) ([0]) ([(Item.mk (0) (0))]) (some 0)), 0), ((Shelf.mk (1) ([1]) ([(Item.mk (1) (1))]) (some 1)), 1)]

def Shelf_through_mut_never_stops : Prop := ∀ input : Shelf × Int, Shelf_through_mut.valid input = true → (Shelf_through_mut input).isSome = true

end ShelfThroughMut
