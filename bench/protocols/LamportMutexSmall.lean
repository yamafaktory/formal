namespace LamportMutexSmall

abbrev Proc := Fin 3

def index (p : Proc) : Nat := p.val

inductive Message where
  | req (clock : Nat)
  | ack
  | rel
  deriving DecidableEq

structure State where
  n : Nat
  clock : Proc → Nat
  req : Proc → Proc → Nat
  ack : Proc → Proc → Bool
  network : Proc → Proc → List Message
  crit : Proc → Bool

inductive Action where
  | start (n : Nat)
  | request (p : Proc)
  | enter (p : Proc)
  | leave (p : Proc)
  | receiveRequest (p q : Proc)
  | receiveAck (p q : Proc)
  | receiveRelease (p q : Proc)

def init : State :=
  ⟨3, fun _ => 1, fun _ _ => 0, fun _ _ => false, fun _ _ => [], fun _ => false⟩

def beats (s : State) (p q : Proc) : Prop :=
  s.req p q = 0 ∨ s.req p p < s.req p q ∨ (s.req p p = s.req p q ∧ p < q)

instance (s : State) (p q : Proc) : Decidable (beats s p q) := by
  unfold beats
  infer_instance

def broadcast (s : State) (p : Proc) (m : Message) : Proc → Proc → List Message :=
  fun a b => if a = p ∧ b ≠ p ∧ index b < s.n then s.network a b ++ [m] else s.network a b

def step (s : State) : Action → State
  | .start n => if s.n = 0 then { s with n := n } else s
  | .request p =>
    if index p < s.n ∧ s.req p p = 0 then
      { s with
        req := fun a b => if a = p ∧ b = p then s.clock p else s.req a b
        network := broadcast s p (.req (s.clock p))
        ack := fun a b => if a = p then decide (b = p) else s.ack a b }
    else s
  | .enter p =>
    if index p < s.n ∧ (∀ q, index q < s.n → s.ack p q = true) ∧
        (∀ q, index q < s.n → q ≠ p → beats s p q) then
      { s with crit := fun a => if a = p then true else s.crit a }
    else s
  | .leave p =>
    if s.crit p = true then
      { s with
        crit := fun a => if a = p then false else s.crit a
        network := broadcast s p .rel
        req := fun a b => if a = p ∧ b = p then 0 else s.req a b
        ack := fun a b => if a = p then false else s.ack a b }
    else s
  | .receiveRequest p q =>
    if index p < s.n ∧ index q < s.n ∧ p ≠ q then
      match s.network q p with
      | .req c :: rest =>
        { s with
          req := fun a b => if a = p ∧ b = q then c else s.req a b
          clock := fun a => if a = p then (if s.clock p < c then c + 1 else s.clock p + 1)
            else s.clock a
          network := fun a b => if a = q ∧ b = p then rest
            else if a = p ∧ b = q then s.network p q ++ [.ack] else s.network a b }
      | _ => s
    else s
  | .receiveAck p q =>
    if index p < s.n ∧ index q < s.n ∧ p ≠ q then
      match s.network q p with
      | .ack :: rest =>
        { s with
          ack := fun a b => if a = p ∧ b = q then true else s.ack a b
          network := fun a b => if a = q ∧ b = p then rest else s.network a b }
      | _ => s
    else s
  | .receiveRelease p q =>
    if index p < s.n ∧ index q < s.n ∧ p ≠ q then
      match s.network q p with
      | .rel :: rest =>
        { s with
          req := fun a b => if a = p ∧ b = q then 0 else s.req a b
          network := fun a b => if a = q ∧ b = p then rest else s.network a b }
      | _ => s
    else s

def Action.samples : List Action :=
  (List.finRange 3).flatMap fun p =>
    [.request p, .enter p, .leave p] ++ (List.finRange 3).flatMap fun q =>
      [.receiveRequest p q, .receiveAck p q, .receiveRelease p q]

def depth : Nat := 11

def mutex (s : State) : Prop := ∀ p q, s.crit p = true → s.crit q = true → p = q

def bounded_network (s : State) : Prop := ∀ p q, (s.network p q).length ≤ 3

end LamportMutexSmall
