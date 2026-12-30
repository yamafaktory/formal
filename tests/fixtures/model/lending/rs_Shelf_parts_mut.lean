namespace ShelfPartsMut

def Int.samples : List Int := [0, 1, -1, 2, 255, 4, 3, 5]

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

/-- code: code.rs Shelf.parts_mut
Its answer can refer to a value that it changes, and the model gives that value as it is when the function returns. -/
def Shelf_parts_mut (input : Shelf) : Option ((Int × (List Int)) × Shelf) := do
  let mut self : Shelf := input
  self := { self with bytes := (self.bytes ++ [4]) }
  return ((self.size, self.bytes), self)

def Shelf_parts_mut.valid (input : Shelf) : Bool := (Shelf.fits input)

def Shelf_parts_mut.inputs : List Shelf := [(Shelf.mk (0) ([0]) ([(Item.mk (0) (0))]) (some 0)), (Shelf.mk (1) ([1]) ([(Item.mk (1) (1))]) (some 1))]

def Shelf_parts_mut_never_stops : Prop := ∀ input : Shelf, Shelf_parts_mut.valid input = true → (Shelf_parts_mut input).isSome = true

end ShelfPartsMut
