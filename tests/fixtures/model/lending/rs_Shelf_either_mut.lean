namespace ShelfEitherMut

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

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

/-- code: code.rs Shelf.either_mut
Its answer can refer to a value that it changes, and the model gives that value as it is when the function returns. -/
def Shelf_either_mut (input : Shelf × Bool) : Option (Int × Shelf) := do
  let mut self : Shelf := input.1
  let first : Bool := input.2
  let v'2 : Int ← if first then
    pure self.size
  else
    self := { self with size := (u8.wrap (self.size + 1)) }
    let v'1 ← (Lang.item self.bytes 0)
    pure v'1
  return (v'2, self)

def Shelf_either_mut.valid (input : Shelf × Bool) : Bool := (Shelf.fits input.1)

def Shelf_either_mut.inputs : List (Shelf × Bool) := [((Shelf.mk (0) ([0]) ([(Item.mk (0) (0))]) (some 0)), false), ((Shelf.mk (1) ([1]) ([(Item.mk (1) (1))]) (some 1)), true)]

def Shelf_either_mut_never_stops : Prop := ∀ input : Shelf × Bool, Shelf_either_mut.valid input = true → (Shelf_either_mut input).isSome = true

end ShelfEitherMut
