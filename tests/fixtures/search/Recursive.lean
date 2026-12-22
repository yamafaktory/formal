namespace Recursive

def sorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ sorted (b :: rest)

inductive Tree where
  | leaf
  | node (l : Tree) (a : Nat) (r : Tree)

def Tree.all (p : Nat → Prop) : Tree → Prop
  | .leaf => True
  | .node l a r => l.all p ∧ p a ∧ r.all p

def Tree.ordered : Tree → Prop
  | .leaf => True
  | .node l a r => l.all (· < a) ∧ r.all (a < ·) ∧ l.ordered ∧ r.ordered

def evens : Nat → Prop
  | 0 => True
  | 1 => False
  | n + 2 => evens n

abbrev low : List Nat → Prop
  | [] => True
  | a :: rest => a < 5 ∧ low rest

abbrev near (a b : Nat) : Prop := a < b + 5

def low_wrong : Prop := ∀ l : List Nat, low l
def near_wrong : Prop := ∀ a b : Nat, near a b
def always_sorted_wrong : Prop := ∀ l : List Nat, sorted l
def tail_sorted : Prop := ∀ l : List Nat, sorted l → sorted l.tail
def always_ordered_wrong : Prop := ∀ t : Tree, t.ordered
def always_even_wrong : Prop := ∀ n : Nat, evens n
def even_step : Prop := ∀ n : Nat, evens n → evens (n + 2)

mutual
def evenM : Nat → Prop
  | 0 => True
  | n + 1 => oddM n
def oddM : Nat → Prop
  | 0 => False
  | n + 1 => evenM n
end

def halves (n : Nat) : Prop :=
  if h : n ≤ 1 then True else n % 2 = 0 ∧ halves (n / 2)
termination_by n
decreasing_by omega

inductive Rose where
  | mk (n : Nat) (kids : List Rose)

mutual
def Rose.small : Rose → Prop
  | .mk n kids => n < 3 ∧ smalls kids
def smalls : List Rose → Prop
  | [] => True
  | r :: rs => r.small ∧ smalls rs
end

def every (p : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: rest => p a ∧ every p rest

def member (a : Nat) : List Nat → Prop
  | [] => False
  | b :: rest => a = b ∨ member a rest

def upto (f : Nat → Nat) : Nat → Prop
  | 0 => True
  | n + 1 => f n ≤ n ∧ upto f n

def linked {α : Type} (r : α → α → Prop) : List α → Prop
  | a :: b :: rest => r a b ∧ linked r (b :: rest)
  | _ => True

def big : Nat → Prop
  | 0 => False
  | n + 1 => n > 50 ∨ big n

def mutual_wrong : Prop := ∀ n : Nat, evenM n
def mutual_right : Prop := ∀ n : Nat, evenM n → evenM (n + 2)
def halves_wrong : Prop := ∀ n : Nat, halves n
def halves_right : Prop := ∀ n : Nat, halves n → halves (2 * n)
def rose_wrong : Prop := ∀ r : Rose, r.small
def every_wrong : Prop := ∀ l : List Nat, every (fun a => a < 5) l
def every_right : Prop := ∀ l : List Nat, every (fun a => a < 5) l → every (fun a => a < 6) l
def member_wrong : Prop := ∀ (a : Nat) (l : List Nat), member a l → member a l.tail
def member_right : Prop := ∀ (a : Nat) (l : List Nat), member a l ↔ a ∈ l
def upto_wrong : Prop := ∀ (f : Nat → Nat) (n : Nat), upto f n
def linked_wrong : Prop := ∀ l : List Nat, linked (fun a b => a ≤ b) l
def linked_right : Prop :=
  ∀ l : List Nat, linked (fun a b => a ≤ b) l → linked (fun a b => a ≤ b + 1) l
def big_wrong : Prop := ∀ n : Nat, big n

end Recursive
