namespace ShelfItemMut

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.firstOf {α : Type} (xs : List α) (f : α → Bool) : Option α := xs.find? f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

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

/-- code: code.rs Shelf.item_mut
Its answer can refer to a value that it changes, and the model gives that value as it is when the function returns. -/
def Shelf_item_mut (input : Shelf × Int) : Option ((Option Item) × Shelf) := do
  let mut self : Shelf := input.1
  let id : Int := input.2
  return ((Lang.firstOf self.items (fun (v'1 : Item) => (v'1.id == id))), self)

def Shelf_item_mut.valid (input : Shelf × Int) : Bool := (Shelf.fits input.1) && (u8 input.2).isSome

def Shelf_item_mut.inputs : List (Shelf × Int) := [((Shelf.mk (0) ([0]) ([(Item.mk (0) (0))]) (some 0)), 0), ((Shelf.mk (1) ([1]) ([(Item.mk (1) (1))]) (some 1)), 1)]

def Shelf_item_mut_never_stops : Prop := ∀ input : Shelf × Int, Shelf_item_mut.valid input = true → (Shelf_item_mut input).isSome = true

end ShelfItemMut
