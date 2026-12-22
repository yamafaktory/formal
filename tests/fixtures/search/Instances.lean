import Plausible

namespace Instances

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (a : α) (r : Tree α)

def Tree.size {α : Type} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + r.size + 1

def Tree.comb {α : Type} [Inhabited α] : Nat → Tree α
  | 0 => .leaf
  | n + 1 => .node .leaf default (Tree.comb n)

instance {α : Type} [Inhabited α] : Plausible.Shrinkable (Tree α) := ⟨fun _ => []⟩
instance {α : Type} [Inhabited α] : Plausible.Arbitrary (Tree α) := ⟨pure (Tree.comb 12)⟩

class Config where
  limit : Nat

structure Holder where
  config : Config

structure Op where
  a : Nat
  b : Nat

abbrev Ops := List Op

def Op.samples : Ops := [⟨7123, 8456⟩]

structure Outer where
  op : Op
  c : Bool

structure Assoc (α : Type) where
  items : List (Nat × α)

inductive Json where
  | num (n : Nat)
  | arr (l : List Json)
  | obj (m : Assoc Json)

def Json.width : Json → Nat
  | .num _ => 1
  | .arr l => l.length
  | .obj m => m.items.length

structure Grid (α : Type) where
  rows : List (List (List α))
deriving Repr, DecidableEq

instance : Plausible.Shrinkable (Grid Nat) := ⟨fun _ => []⟩
instance : Plausible.Arbitrary (Grid Nat) := ⟨pure ⟨[[[4711]]]⟩⟩

def member {α : Type} (a : α) : List α → Prop
  | [] => False
  | b :: rest => a = b ∨ member a rest

def size_wrong : Prop := ∀ t : Tree Nat, t.size * t.size ≠ 100 + 44
def size_right : Prop := ∀ t : Tree Nat, t.size = 12
def config_wrong : Prop := ∀ c : Config, c.limit < 3
def holder_wrong : Prop := ∀ h : Holder, h.config.limit < 3
def outer_wrong : Prop := ∀ o : Outer, o.op.a + o.op.b ≠ 15000 + 579
def grid_wrong : Prop := ∀ g : Grid Nat, g.rows.flatten.flatten.sum ≠ 4700 + 11
def json_right : Prop := ∀ j : Json, j.width < 500
def member_wrong : Prop := ∀ (a : Nat) (l : List Nat), member a l
def member_right : Prop := ∀ (a : Nat) (l : List Nat), member a (a :: l)

end Instances
