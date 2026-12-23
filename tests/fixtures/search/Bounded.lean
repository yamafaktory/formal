namespace Bounded

def tabled (table : Int → Option Int) (limit f : Int) : Prop :=
  ∃ i, 0 ≤ i ∧ i ≤ limit ∧ table i = some f

def below (lo : Nat → Int) (n : Nat) (f : Int) : Prop := ∃ p, p < n ∧ lo p = f

def positions : Prop := ∀ l : List Int, ∃ i : Int, 0 ≤ i ∧ i ≤ l.length ∧ l.length = i

def positions_wrong : Prop := ∀ l : List Int, ∃ i : Int, 0 ≤ i ∧ i < 2 ∧ l.length = i

def writers : Prop := ∀ n : Nat, ∃ p, p < n + 1 ∧ p = n

def writers_wrong : Prop := ∀ n : Nat, ∃ p, p < 2 ∧ p = n

def helper_wrong : Prop := ∀ n : Nat, below (fun p => p) n 1

def table_wrong : Prop := ∀ (table : Int → Option Int) (f : Int), tabled table 2 f

def between : Prop := ∀ a b : Int, a < b → ∃ i, a < i ∧ i ≤ b ∧ i = b

def every_wrong : Prop := ∀ a b : Int, ∀ i, a ≤ i → i < b → i ≠ 3

end Bounded
