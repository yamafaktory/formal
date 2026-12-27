namespace LamportThreeBit.Proof

def Inside (a b j : Nat) : Prop := within a b j

def Late (p : Phase) : Prop := p = .checking ∨ p = .critical

structure Good (s : State) : Prop where
  below : ∀ u, s.pc u ≠ .idle → u < s.n
  takes_part : ∀ u, s.y u = false ↔ s.pc u = .idle
  shown : ∀ u, Late (s.pc u) → s.x u = true
  one_window : ∀ i j, i ≠ j → Late (s.pc i) → Late (s.pc j) →
    ¬ (Inside (s.f i) i j ∧ Inside (s.f j) j i)
  entered : ∀ i j, i ≠ j → s.pc i = .critical → Late (s.pc j) → ¬ Inside (s.f j) j i
  alone : ∀ i j, s.pc i = .critical → s.pc j = .critical → i = j

theorem good_begun (n : Nat) : Good (begun n) := by constructor <;> simp [begun, Late]

theorem good_step (s : State) (a : Action) (h : Good s) : Good (step s a) := by
  obtain ⟨below, takes_part, shown, one_window, entered, alone⟩ := h
  cases a <;> simp only [step] <;> split <;> first
    | exact ⟨below, takes_part, shown, one_window, entered, alone⟩
    | exact good_begun _
    | (rename_i g
       have g1 := g.1
       have g2 := g.2
       clear g
       have hW : ∀ a b j, within a b j ↔ Inside a b j := fun _ _ _ => Iff.rfl
       try simp only [hW] at g2
       clear hW
       simp only [Late] at *
       constructor <;> (try simp only [Late]) <;> grind)

theorem good_run (actions : List Action) : ∀ s, Good s → Good (actions.foldl step s) := by
  induction actions with
  | nil => exact fun _ h => h
  | cons a rest next => exact fun s h => next _ (good_step s a h)

end LamportThreeBit.Proof

theorem LamportThreeBit.mutual_exclusion.always.holds : LamportThreeBit.mutual_exclusion.always := by
  intro actions
  have good : Proof.Good (run actions) := Proof.good_run actions init (Proof.good_begun 0)
  exact good.alone
