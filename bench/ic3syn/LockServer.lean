namespace LockServer

structure State where
  semaphore : Nat → Bool
  clientlocks : Nat → Nat → Bool
inductive Action where
  | connect (c s : Nat)
  | disconnect (c s : Nat)
def init : State := ⟨fun _ => true, fun _ _ => false⟩
def step (s : State) : Action → State
  | .connect c v => if s.semaphore v = true then
      { clientlocks := fun a b => if a = c ∧ b = v then true else s.clientlocks a b,
        semaphore := fun b => if b = v then false else s.semaphore b } else s
  | .disconnect c v => if s.clientlocks c v = true then
      { clientlocks := fun a b => if a = c ∧ b = v then false else s.clientlocks a b,
        semaphore := fun b => if b = v then true else s.semaphore b } else s
def safety (s : State) : Prop :=
  ∀ ci cj v, s.clientlocks ci v = true → s.clientlocks cj v = true → ci = cj

end LockServer
