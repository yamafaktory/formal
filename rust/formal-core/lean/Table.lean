namespace Temporal

inductive Table (β : Type) where
  | leaf
  | node (left : Table β) (entry : β) (right : Table β)

def Table.find {β : Type} : Table β → Nat → Option β
  | .leaf, _ => none
  | .node left entry right, i =>
    match i with
    | 0 => some entry
    | i + 1 => bif Nat.beq (i % 2) 0 then left.find (i / 2) else right.find (i / 2)

def Table.every {β : Type} (f : β → Bool) : Table β → Bool
  | .leaf => true
  | .node left entry right => f entry && (left.every f && right.every f)

theorem Table.every_find {β : Type} {f : β → Bool} {t : Table β} (h : t.every f = true) :
    ∀ {i e}, t.find i = some e → f e = true := by
  induction t with
  | leaf => intro i e he; simp [Table.find] at he
  | node left entry right hl hr =>
    simp only [Table.every, Bool.and_eq_true] at h
    intro i e he
    cases i with
    | zero => simp only [Table.find, Option.some.injEq] at he; exact he ▸ h.1
    | succ i =>
      simp only [Table.find] at he
      cases hb : Nat.beq (i % 2) 0 <;> simp only [hb, cond] at he
      · exact hr h.2.2 he
      · exact hl h.2.1 he

protected def row {n : Nat} {β : Type} (values : List β) (size : values.length = n)
    (i : Fin n) : β :=
  values.get (i.cast size.symm)

protected def decideRows {n : Nat} {β : Type} [DecidableEq β] :
    DecidableEq (Fin n → β) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) ⟨funext, fun h _ => h ▸ rfl⟩

theorem zip_covers {α : Type} : ∀ {as : List α} {ks : List Nat}, as.length = ks.length →
    ∀ a ∈ as, ∃ k, (a, k) ∈ as.zip ks
  | [], _, _, _, ha => by simp at ha
  | _ :: _, [], h, _, _ => by simp at h
  | b :: as, j :: ks, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨j, by simp⟩
    · obtain ⟨k, hk⟩ := zip_covers (Nat.succ.inj h) a ha
      exact ⟨k, by simp [hk]⟩

end Temporal
