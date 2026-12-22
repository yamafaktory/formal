namespace Parameters

inductive Tree (α : Type) where
  | leaf
  | node (kids : List (Tree α)) (a : α)

inductive Expr (β : Type) (n : Nat) where
  | lit (b : β)
  | var (i : Fin (n + 1))
  | add (l r : Expr β n)

structure Box (α : Type) where
  val : α
  tag : Option α
deriving DecidableEq

structure Outer where
  box : Box Nat
  tree : Tree Bool

inductive Res (ε α : Type) where
  | ok (a : α)
  | err (e : ε)

structure Vec (α : Type) (n : Nat) where
  items : List α
  ok : items.length ≤ n

structure Req where
  path : Nat
  body : Nat

def Box.samples : List (Box Nat) := [⟨7123, none⟩]

mutual
inductive Ev (α : Type) where
  | nil
  | cons (a : α) (o : Od α)
inductive Od (α : Type) where
  | cons (a : α) (e : Ev α)
end

def Tree.depth {α : Type} : Tree α → Nat
  | .leaf => 0
  | .node kids _ => kids.length + 1

def Expr.size {β : Type} {n : Nat} : Expr β n → Nat
  | .lit _ | .var _ => 1
  | .add l r => l.size + r.size

def Ev.empty {α : Type} : Ev α → Bool
  | .nil => true
  | .cons .. => false

def Tree.all {α : Type} (p : α → Prop) : Tree α → Prop
  | .leaf => True
  | .node _ a => p a

def tree_wrong : Prop := ∀ t : Tree Nat, t.depth < 2
def expr_wrong : Prop := ∀ e : Expr Bool 2, e.size < 3
def expr_right : Prop := ∀ e : Expr Bool 2, 0 < e.size
def outer_wrong : Prop := ∀ o : Outer, o.box.val < 5
def outer_tree_wrong : Prop := ∀ o : Outer, o.tree.depth < 1
def res_wrong : Prop :=
  ∀ r : Res String (List Nat), match r with | .ok l => l.length < 2 | .err _ => True
def sample_wrong : Prop := ∀ b : Box Nat, b.val ≠ 7000 + 123
def nested_wrong : Prop := ∀ t : Tree (Box Bool), t.depth < 2
def mutual_wrong : Prop := ∀ e : Ev Nat, e.empty = true
def eq_wrong : Prop := ∀ a b : Tree Nat, a = b
def all_wrong : Prop := ∀ t : Tree Nat, t.all (fun a => a < 4)
def poly_wrong : Prop := ∀ (α : Type) (t : Tree α), t.depth < 2
def req_wrong : Prop := ∀ r : Res Req Nat, match r with | .ok _ => True | .err e => e.path < 3

structure Pair (α β : Type) where
  fst : α
  snd : β

def Pair.swap {α β : Type} (p : Pair α β) : Pair β α := ⟨p.snd, p.fst⟩

def swap_wrong : Prop := ∀ p : Pair Nat Nat, p.swap.fst = p.fst
def swap_twice : Prop := ∀ p : Pair Nat Nat, p.swap.swap = p

end Parameters
