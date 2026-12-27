namespace BlockingQueue

structure State where
  producers : Nat
  consumers : Nat
  capacity : Nat
  buffer : List Nat
  waitingProducer : Nat → Bool
  waitingConsumer : Nat → Bool

inductive Action where
  | start (producers consumers capacity : Nat)
  | put (p woken : Nat)
  | get (c woken : Nat)

def init : State := ⟨0, 0, 0, [], fun _ => false, fun _ => false⟩

def step (s : State) : Action → State
  | .start p c k =>
    if s.producers = 0 ∧ 0 < p ∧ 0 < c ∧ 0 < k then
      { s with producers := p, consumers := c, capacity := k }
    else s
  | .put p woken =>
    if p < s.producers ∧ s.waitingProducer p = false then
      if s.buffer.length < s.capacity then
        if s.waitingConsumer woken = true then
          { s with
            buffer := s.buffer ++ [p]
            waitingConsumer := fun c => if c = woken then false else s.waitingConsumer c }
        else if ∀ c, c < s.consumers → s.waitingConsumer c = false then { s with buffer := s.buffer ++ [p] }
        else s
      else { s with waitingProducer := fun q => if q = p then true else s.waitingProducer q }
    else s
  | .get c woken =>
    if c < s.consumers ∧ s.waitingConsumer c = false then
      if s.buffer ≠ [] then
        if s.waitingProducer woken = true then
          { s with
            buffer := s.buffer.tail
            waitingProducer := fun p => if p = woken then false else s.waitingProducer p }
        else if ∀ p, p < s.producers → s.waitingProducer p = false then { s with buffer := s.buffer.tail }
        else s
      else { s with waitingConsumer := fun d => if d = c then true else s.waitingConsumer d }
    else s

def deadlock_freedom (s : State) : Prop :=
  0 < s.producers →
    ¬((∀ p, p < s.producers → s.waitingProducer p = true) ∧
      ∀ c, c < s.consumers → s.waitingConsumer c = true)

end BlockingQueue
