namespace LockservAutomaton

structure State where
  lock_msg : Nat → Bool
  unlock_msg : Nat → Bool
  grant_msg : Nat → Bool
  holds_lock : Nat → Bool
  held : Bool
inductive Action where
  | lock (n : Nat)
  | unlock (n : Nat)
  | recvLock (n : Nat)
  | recvGrant (n : Nat)
  | recvUnlock (n : Nat)
def init : State := ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false, false⟩
def step (s : State) : Action → State
  | .lock n => { s with lock_msg := fun a => if a = n then true else s.lock_msg a }
  | .unlock n => if s.holds_lock n = true then
      { s with holds_lock := fun a => if a = n then false else s.holds_lock a,
               unlock_msg := fun a => if a = n then true else s.unlock_msg a } else s
  | .recvLock n => if s.lock_msg n = true ∧ s.held = false then
      { s with held := true,
               lock_msg := fun a => if a = n then false else s.lock_msg a,
               grant_msg := fun a => if a = n then true else s.grant_msg a } else s
  | .recvGrant n => if s.grant_msg n = true then
      { s with grant_msg := fun a => if a = n then false else s.grant_msg a,
               holds_lock := fun a => if a = n then true else s.holds_lock a } else s
  | .recvUnlock n => if s.unlock_msg n = true then
      { s with unlock_msg := fun a => if a = n then false else s.unlock_msg a,
               held := false } else s
def safety (s : State) : Prop := ∀ x y, s.holds_lock x = true → s.holds_lock y = true → x = y

end LockservAutomaton
