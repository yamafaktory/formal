namespace ShelfScannedMut

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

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

/-- code: code.rs Shelf.scanned_mut
Its answer can refer to a value that it changes, and the model gives that value as it is when the function returns. -/
def Shelf_scanned_mut (input : Shelf × Int) : Option ((Lang.Result Item Int) × Shelf) := do
  let mut self : Shelf := input.1
  let id : Int := input.2
  for v'1 in (Lang.range 0 (Int.ofNat (List.length self.items))) do
    let v'2 ← (Lang.item self.items v'1)
    let mut item : Item := v'2
    item := { item with count := (u8.wrap (item.count + 1)) }
    self := { self with items := (List.set self.items (Int.toNat v'1) item) }
    if (item.id == id) then
      return ((Lang.Result.ok item), self)
    pure ()
  return ((Lang.Result.error id), self)

def Shelf_scanned_mut.valid (input : Shelf × Int) : Bool := (Shelf.fits input.1) && (u8 input.2).isSome

def Shelf_scanned_mut.inputs : List (Shelf × Int) := [((Shelf.mk (0) ([0]) ([(Item.mk (0) (0))]) (some 0)), 0), ((Shelf.mk (1) ([1]) ([(Item.mk (1) (1))]) (some 1)), 1)]

def Shelf_scanned_mut_never_stops : Prop := ∀ input : Shelf × Int, Shelf_scanned_mut.valid input = true → (Shelf_scanned_mut input).isSome = true

end ShelfScannedMut
