namespace TransactionCommit

def size : Nat := 3
inductive Phase where
  | working | prepared | committed | aborted
  deriving DecidableEq
structure State where
  rm : Nat → Phase
inductive Action where
  | prepare (r : Nat)
  | commit (r : Nat)
  | abort (r : Nat)
def init : State := ⟨fun _ => .working⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .prepare r => if r < size ∧ s.rm r = .working then
      { s with rm := fun q => if q = r then .prepared else s.rm q } else s
  | .commit r => if r < size ∧ s.rm r = .prepared ∧
        (∀ q < size, s.rm q = .prepared ∨ s.rm q = .committed) then
      { s with rm := fun q => if q = r then .committed else s.rm q } else s
  | .abort r => if r < size ∧ (s.rm r = .working ∨ s.rm r = .prepared) ∧
        (∀ q, s.rm q ≠ .committed) then
      { s with rm := fun q => if q = r then .aborted else s.rm q } else s
def safety (s : State) : Prop := ∀ r q, ¬(s.rm r = .aborted ∧ s.rm q = .committed)

end TransactionCommit
