import Formal.Temporal

namespace AlternatingBit

structure Message where
  value : Option Nat
  bit : Bool
  deriving DecidableEq

structure State where
  senderArray : Nat → Option Nat
  receiverArray : Nat → Option Nat
  senderI : Nat
  senderGenI : Nat
  receiverI : Nat
  senderBit : Bool
  receiverBit : Bool
  dataChan : List Message
  ackChan : List Bool

inductive Action where
  | generate (v : Nat)
  | sendData
  | receiveAck
  | receiveData
  | sendAck
  | dropData (i : Nat)
  | dropAck (i : Nat)

def init : State := ⟨fun _ => none, fun _ => none, 0, 0, 0, false, false, [], []⟩

def step (s : State) : Action → State
  | .generate v =>
    { s with
      senderArray := fun i => if i = s.senderGenI then some v else s.senderArray i
      senderGenI := s.senderGenI + 1 }
  | .sendData =>
    if s.senderArray s.senderI ≠ none then
      { s with dataChan := s.dataChan ++ [⟨s.senderArray s.senderI, s.senderBit⟩] }
    else s
  | .receiveAck =>
    match s.ackChan with
    | [] => s
    | bit :: rest =>
      if bit = s.senderBit then
        { s with ackChan := rest, senderBit := !s.senderBit, senderI := s.senderI + 1 }
      else { s with ackChan := rest }
  | .receiveData =>
    match s.dataChan with
    | [] => s
    | m :: rest =>
      if m.bit = s.receiverBit then
        { s with
          dataChan := rest
          receiverBit := !s.receiverBit
          receiverArray := fun i => if i = s.receiverI then m.value else s.receiverArray i
          receiverI := s.receiverI + 1 }
      else { s with dataChan := rest }
  | .sendAck => { s with ackChan := s.ackChan ++ [!s.receiverBit] }
  | .dropData i => { s with dataChan := s.dataChan.eraseIdx i }
  | .dropAck i => { s with ackChan := s.ackChan.eraseIdx i }

def values_from_sender (s : State) : Prop :=
  ∀ i, s.receiverArray i ≠ none → s.receiverArray i = s.senderArray i

def data_delivery : Prop :=
  ∀ i, Temporal.leadsTo init step
    (fun run => Temporal.weak init step (· = .sendData) run ∧
      Temporal.weak init step (· = .sendAck) run ∧
      Temporal.strong init step (· = .receiveData) run ∧
      Temporal.strong init step (· = .receiveAck) run)
    (fun s => s.senderArray i ≠ none) (fun s => s.receiverArray i ≠ none)

end AlternatingBit
