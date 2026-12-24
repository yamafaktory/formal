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

def other_side_wrong : Prop := ∀ x : Int, ∃ i, i ≥ 0 ∧ i < 2 ∧ x = i

def other_order_wrong : Prop := ∀ x : Int, ∃ i, i < 2 ∧ 0 ≤ i ∧ x = i

def grouped_wrong : Prop := ∀ x : Int, ∃ i, (0 ≤ i ∧ i < 2) ∧ x = i

def range_wrong : Prop := ∀ n : Int, ∃ i, 0 ≤ i ∧ i < n

instance (x : Int) : Decidable (∃ i : Int, 0 ≤ i ∧ i < 10 ^ 12 ∧ x = i) :=
  if h : 0 ≤ x ∧ x < 10 ^ 12 then .isTrue ⟨x, h.1, h.2, rfl⟩
  else .isFalse fun ⟨_, low, high, same⟩ => h (same ▸ ⟨low, high⟩)

def own_instance_wrong : Prop := ∀ x : Int, ∃ i, 0 ≤ i ∧ i < 10 ^ 12 ∧ x = i

def natural : Prop := ∀ n : Nat, ∃ l, 1 ≤ l ∧ l ≤ n + 1 ∧ l = n + 1

def natural_wrong : Prop := ∀ n : Nat, ∃ l, 1 ≤ l ∧ l ≤ n + 1 ∧ l = n

def natural_last_wrong : Prop := ∀ n : Nat, ∃ l, l = n ∧ l < 2

def inside : Prop := ∀ n : Nat, ∃ i : Int, 0 ≤ i ∧ i ≤ n ∧ ∀ j : Int, 0 ≤ j → j < i → j < n

def inside_wrong : Prop :=
  ∀ (f : Int → Bool) (n : Nat), ∃ i : Int, 0 ≤ i ∧ i ≤ n ∧ ∀ j : Int, 0 ≤ j → j ≤ i → f j = true

def inside_grouped_wrong : Prop :=
  ∀ (f : Nat → Bool) (n : Nat), ∃ i, i ≤ n ∧ ∀ j, 0 < j ∧ j ≤ 2 → f j = true

def guarded_wrong : Prop :=
  ∀ f : Nat → Bool, (∀ i, 1 ≤ i → i < 3 → f i = true) → ∃ i, i < 1 ∧ f i = true

def far : Prop := ∀ n : Nat, ∃ l, n + 2 ^ 33 ≤ l ∧ l < n + 2 ^ 33 + 4 ∧ l % 4 = 0

def far_wrong : Prop := ∀ n : Nat, ∃ l, n + 2 ^ 33 ≤ l ∧ l < n + 2 ^ 33 + 3 ∧ l % 4 = 0

def far_inside_wrong : Prop :=
  ∀ n : Nat, ∃ i, i ≤ n ∧ ∀ l, 2 ^ 33 < l → l ≤ 2 ^ 33 + 4 → l % 4 ≠ i

end Bounded
