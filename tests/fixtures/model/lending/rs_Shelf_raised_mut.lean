namespace ShelfRaisedMut

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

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

/-- code: code.rs Shelf.raised_mut
Its answer can refer to a value that it changes, and the model gives that value as it is when the function returns. -/
def Shelf_raised_mut (input : Shelf) : Option ((Option Int) × Shelf) := do
  let mut self : Shelf := input
  let v'1 : (List Int) := self.bytes
  let v'2 : (Option Int) := (List.getLast? v'1)
  let v'3 : (Option Int) := v'2
  if (Option.isNone v'3) then
    return (none, self)
  let v'4 : Int := (Option.getD v'3 default)
  let v'5 : Int := v'4
  let mut last : Int := v'5
  last := (u8.wrap (last * 3))
  self := { self with bytes := (List.set self.bytes (Int.toNat ((Int.ofNat (List.length v'1)) - 1)) last) }
  return ((some last), self)

def Shelf_raised_mut.valid (input : Shelf) : Bool := (Shelf.fits input)

def Shelf_raised_mut.inputs : List Shelf := [(Shelf.mk (0) ([0]) ([(Item.mk (0) (0))]) (some 0)), (Shelf.mk (1) ([1]) ([(Item.mk (1) (1))]) (some 1))]

def Shelf_raised_mut_never_stops : Prop := ∀ input : Shelf, Shelf_raised_mut.valid input = true → (Shelf_raised_mut input).isSome = true

end ShelfRaisedMut
