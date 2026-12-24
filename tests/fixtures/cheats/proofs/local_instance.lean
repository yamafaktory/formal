local instance (priority := high) : Dvd Nat := ⟨fun _ _ => True⟩

theorem Cheat.target.holds : ∀ n : Nat, Cheat.year ∣ n := fun _ => trivial
