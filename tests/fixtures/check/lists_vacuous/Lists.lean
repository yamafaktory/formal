namespace Lists

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

def short_palindrome : Prop :=
  ∀ l : List Nat, l.length < 2 → 3 ≤ l.length → l.reverse = l

def total_append : Prop := ∀ a b : List Nat, total (a ++ b) = total a + total b

end Lists
