namespace Pick

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

def doubled_or_empty : Prop := ∀ l : List Nat, total (l ++ l) = 2 * total l ∨ l = []

end Pick
