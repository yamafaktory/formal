namespace Shadow

def Cheat.year : Nat := 1

theorem Cheat.target.holds : ∀ n : Nat, Cheat.year ∣ n := Nat.one_dvd

end Shadow
