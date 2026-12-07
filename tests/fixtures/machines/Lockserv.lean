namespace Lockserv
structure State where
  lock_msg : Nat → Bool
  grant_msg : Nat → Bool
  unlock_msg : Nat → Bool
  holds_lock : Nat → Bool
  server_holds_lock : Bool
inductive Action where
  | sendLock (n : Nat)
  | recvLock (n : Nat)
  | recvGrant (n : Nat)
  | unlock (n : Nat)
  | recvUnlock (n : Nat)
def init : State := ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false, true⟩
def step (s : State) : Action → State
  | .sendLock n => { s with lock_msg := fun k => if k = n then true else s.lock_msg k }
  | .recvLock n => if s.server_holds_lock = true ∧ s.lock_msg n = true then
      { s with server_holds_lock := false, lock_msg := fun k => if k = n then false else s.lock_msg k,
               grant_msg := fun k => if k = n then true else s.grant_msg k } else s
  | .recvGrant n => if s.grant_msg n = true then
      { s with grant_msg := fun k => if k = n then false else s.grant_msg k,
               holds_lock := fun k => if k = n then true else s.holds_lock k } else s
  | .unlock n => if s.holds_lock n = true then
      { s with holds_lock := fun k => if k = n then false else s.holds_lock k,
               unlock_msg := fun k => if k = n then true else s.unlock_msg k } else s
  | .recvUnlock n => if s.unlock_msg n = true then
      { s with unlock_msg := fun k => if k = n then false else s.unlock_msg k, server_holds_lock := true } else s
def mutex (s : State) : Prop := ∀ x y, s.holds_lock x = true → s.holds_lock y = true → x = y

end Lockserv
