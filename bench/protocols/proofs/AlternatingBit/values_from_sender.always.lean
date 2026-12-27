namespace AlternatingBit.Proof

structure Good (s : State) : Prop where
  generated : ∀ i, s.senderArray i ≠ none → i < s.senderGenI
  received : ∀ i, s.receiverArray i ≠ none → s.receiverArray i = s.senderArray i
  together : s.senderBit = s.receiverBit → s.receiverI = s.senderI
  current : ∀ m ∈ s.dataChan, m.bit = s.senderBit →
    m.value = s.senderArray s.senderI ∧ s.senderArray s.senderI ≠ none
  data_order : s.dataChan.Pairwise fun m n => m.bit = s.senderBit → n.bit = s.senderBit
  data_apart : s.senderBit ≠ s.receiverBit → ∀ m ∈ s.dataChan, m.bit = s.senderBit
  ack_order : s.ackChan.Pairwise fun a b => a = s.senderBit → b = s.senderBit
  ack_together : s.senderBit = s.receiverBit → ∀ a ∈ s.ackChan, a ≠ s.senderBit
  ahead : s.senderBit ≠ s.receiverBit → s.receiverI = s.senderI + 1

theorem good_init : Good init := by
  constructor <;> simp [init]

theorem good_step (s : State) (a : Action) (h : Good s) : Good (step s a) := by
  obtain ⟨generated, received, together, current, dataOrder, dataApart, ackOrder, ackTogether,
    ahead⟩ := h
  cases a with
  | generate v => constructor <;> simp only [step] <;> grind
  | sendData =>
    simp only [step]
    split
    · constructor <;> simp only [List.pairwise_append, List.mem_append, List.mem_singleton] <;>
        grind
    · exact ⟨generated, received, together, current, dataOrder, dataApart, ackOrder, ackTogether,
        ahead⟩
  | receiveAck =>
    simp only [step]
    split
    · exact ⟨generated, received, together, current, dataOrder, dataApart, ackOrder, ackTogether,
        ahead⟩
    · rename_i bit rest e
      rw [e] at ackOrder ackTogether
      obtain ⟨first, ackOrder⟩ := List.pairwise_cons.mp ackOrder
      split
      · rename_i same
        have apart : s.senderBit ≠ s.receiverBit := fun e => ackTogether e bit (by simp) same
        have data := dataApart apart
        have acks : ∀ b ∈ rest, b = s.senderBit := fun b m => first b m same
        constructor <;> try grind
        · exact List.pairwise_iff_forall_sublist.mpr fun {m n} sub is => by
            have := data m (sub.subset (by simp))
            grind
        · exact List.pairwise_iff_forall_sublist.mpr fun {m n} sub is => by
            have := acks m (sub.subset (by simp))
            grind
      · constructor <;> grind
  | receiveData =>
    simp only [step]
    split
    · exact ⟨generated, received, together, current, dataOrder, dataApart, ackOrder, ackTogether,
        ahead⟩
    · rename_i m rest e
      rw [e] at current dataOrder dataApart
      obtain ⟨first, dataOrder⟩ := List.pairwise_cons.mp dataOrder
      split
      · rename_i same
        by_cases bits : s.senderBit = s.receiverBit
        · have data := fun n h => first n h (same.trans bits.symm)
          have value := current m (by simp) (same.trans bits.symm)
          constructor <;> grind
        · exact absurd ((dataApart bits m (by simp)).symm.trans same) bits
      · constructor <;> grind
  | sendAck =>
    have apart : s.senderBit ≠ s.receiverBit → (!s.receiverBit) = s.senderBit := by
      cases s.senderBit <;> cases s.receiverBit <;> simp
    refine ⟨generated, received, together, current, dataOrder, dataApart, ?_, ?_, ahead⟩
    · refine List.pairwise_append.mpr ⟨ackOrder, by simp, fun a ha b hb same => ?_⟩
      rw [List.mem_singleton.mp hb]
      exact apart fun e => ackTogether e a ha same
    · intro (e : s.senderBit = s.receiverBit) a ha
      change a ≠ s.senderBit
      rcases List.mem_append.mp ha with ha | ha
      · exact ackTogether e a ha
      · rw [List.mem_singleton.mp ha, e]
        cases s.receiverBit <;> simp
  | dropData i =>
    have kept := List.eraseIdx_sublist s.dataChan i
    exact ⟨generated, received, together, fun m h => current m (kept.subset h),
      dataOrder.sublist kept, fun e m h => dataApart e m (kept.subset h), ackOrder, ackTogether,
      ahead⟩
  | dropAck i =>
    have kept := List.eraseIdx_sublist s.ackChan i
    exact ⟨generated, received, together, current, dataOrder, dataApart, ackOrder.sublist kept,
      fun e a h => ackTogether e a (kept.subset h), ahead⟩

theorem good_run (actions : List Action) : ∀ s, Good s → Good (actions.foldl step s) := by
  induction actions with
  | nil => exact fun _ h => h
  | cons a rest next => exact fun s h => next _ (good_step s a h)

end AlternatingBit.Proof

theorem AlternatingBit.values_from_sender.always.holds :
    AlternatingBit.values_from_sender.always :=
  fun actions => (Proof.good_run actions init Proof.good_init).received
