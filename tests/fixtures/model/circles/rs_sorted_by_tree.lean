namespace SortedByTree

def Int.samples : List Int := [0, 1, -1, 2, 255, 8, 7, 9, 6, 11, 10, 12, 100, 99, 101]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

inductive Tree where
  | Leaf
  | Node (x0 : Tree) (x1 : Int) (x2 : Tree)
  deriving DecidableEq, Repr, Inhabited

def Tree.isLeaf : Tree → Bool
  | .Leaf => true
  | _ => false

def Tree.isNode : Tree → Bool
  | .Node _ _ _ => true
  | _ => false

def Tree.getNode : Tree → Tree × Int × Tree
  | .Node x0 x1 x2 => (x0, x1, x2)
  | _ => default

def Tree.fits : Tree → Bool
  | .Leaf  => true
  | .Node y0 y1 y2 => (Tree.fits y0) && (u8 y1).isSome && (Tree.fits y2)

def Tree_with (input : Tree × Int) : Option Tree := do
  let self : Tree := input.1
  let n : Int := input.2
  let v'7 : Tree ← if ((Tree.isLeaf self)) then
    pure (Tree.Node Tree.Leaf n Tree.Leaf)
  else
    let low : Tree := (Tree.getNode self).1
    let held : Int := (Tree.getNode self).2.1
    let high : Tree := (Tree.getNode self).2.2
    let v'6 : Tree ← if (decide (n < held)) then
      let v'2 ← Tree_with (low, n)
      pure (Tree.Node v'2 held high)
    else
      let v'5 : Tree := low
      let v'4 : Int := held
      let v'3 ← Tree_with (high, n)
      pure (Tree.Node v'5 v'4 v'3)
    pure v'6
  return v'7
partial_fixpoint

def Tree_in_order (input : Tree × (List Int)) : Option (List Int) := do
  let self : Tree := input.1
  let mut out : List Int := input.2
  if ((Tree.isNode self)) then
    let low : Tree := (Tree.getNode self).1
    let held : Int := (Tree.getNode self).2.1
    let high : Tree := (Tree.getNode self).2.2
    let v'9 ← Tree_in_order (low, out)
    out := v'9
    let v'10 ← (Lang.nonzero held)
    let v'11 ← (u8 (Int.tdiv 100 v'10))
    out := (out ++ [v'11])
    let v'12 ← Tree_in_order (high, out)
    out := v'12
    pure ()
  return out
partial_fixpoint

def Tree_height (input : Tree) : Option Int := do
  let self : Tree := input
  let v'17 : Int ← if ((Tree.isLeaf self)) then
    pure 0
  else
    let low : Tree := (Tree.getNode self).1
    let high : Tree := (Tree.getNode self).2.2
    let v'14 ← Tree_height (low)
    let v'15 ← Tree_height (high)
    let v'16 ← (usize (1 + (max v'14 v'15)))
    pure v'16
  return v'17
partial_fixpoint

/-- code: code.rs sorted_by_tree -/
def sorted_by_tree (input : List Int) : Option ((List Int) × Int) := do
  let items : List Int := input
  let mut tree : Tree := Tree.Leaf
  for v'1 in items do
    let item : Int := v'1
    let v'8 ← Tree_with (tree, (Int.tmod (u8.wrap (item * 7)) 11))
    tree := v'8
    pure ()
  let mut out : (List Int) := []
  let v'13 ← Tree_in_order (tree, out)
  out := v'13
  let v'19 : (List Int) := out
  let v'18 ← Tree_height (tree)
  return (v'19, v'18)

def sorted_by_tree.valid (input : List Int) : Bool := input.length == 8 && input.all (fun x0 => (u8 x0).isSome)

def sorted_by_tree.inputs : List (List Int) := [[0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 3, 4, 5, 6, 7, 8], [2, 4, 6, 8, 10, 12, 14, 16], [3, 6, 9, 12, 15, 18, 21, 24], [4, 8, 12, 16, 20, 24, 28, 32]]

def sorted_by_tree_never_stops : Prop := ∀ input : List Int, sorted_by_tree.valid input = true → (sorted_by_tree input).isSome = true

end SortedByTree
