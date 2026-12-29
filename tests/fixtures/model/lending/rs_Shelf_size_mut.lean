namespace ShelfSizeMut

def Int.samples : List Int := [0, 1, -1, 2, 255]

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

/-- code: code.rs Shelf.size_mut
Its answer can refer to a value that it changes, and the model gives that value as it is when the function returns. -/
def Shelf_size_mut (input : Shelf) : Option (Int × Shelf) := do
  let mut self : Shelf := input
  return (self.size, self)

def Shelf_size_mut.valid (input : Shelf) : Bool := (Shelf.fits input)

def Shelf_size_mut.inputs : List Shelf := [(Shelf.mk (0) ([0]) ([(Item.mk (0) (0))]) (some 0)), (Shelf.mk (1) ([1]) ([(Item.mk (1) (1))]) (some 1))]

def Shelf_size_mut_never_stops : Prop := ∀ input : Shelf, Shelf_size_mut.valid input = true → (Shelf_size_mut input).isSome = true

end ShelfSizeMut
