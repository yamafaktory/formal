namespace ShardedKvNoLostKeys

structure State where
  table : Nat → Nat → Option Nat
  owner : Nat → Nat → Bool
  transfer_msg : Nat → Nat → Nat → Bool
inductive Action where
  | reshard (k v n_old n_new : Nat)
  | recvTransferMsg (n k v : Nat)
  | put (n k v : Nat)
def init : State := ⟨fun _ _ => none, fun n k => decide (n = k), fun _ _ _ => false⟩
def step (s : State) : Action → State
  | .reshard k v n_old n_new => if s.table n_old k = some v then
      { table := fun n j => if n = n_old ∧ j = k then none else s.table n j,
        owner := fun n j => if n = n_old ∧ j = k then false else s.owner n j,
        transfer_msg := fun n j w =>
          if n = n_new ∧ j = k ∧ w = v then true else s.transfer_msg n j w } else s
  | .recvTransferMsg n k v => if s.transfer_msg n k v = true then
      { transfer_msg := fun m j w =>
          if m = n ∧ j = k ∧ w = v then false else s.transfer_msg m j w,
        table := fun m j => if m = n ∧ j = k then some v else s.table m j,
        owner := fun m j => if m = n ∧ j = k then true else s.owner m j } else s
  | .put n k v => if s.owner n k = true then
      { s with table := fun m j => if m = n ∧ j = k then some v else s.table m j } else s
def safety (s : State) : Prop :=
  (∃ n k v, s.transfer_msg n k v = true) ∨ ∀ k, ∃ n, s.owner n k = true

end ShardedKvNoLostKeys
