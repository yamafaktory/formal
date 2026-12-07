namespace TokenRingAny

theorem pred_val {n : Nat} (i : Fin (n + 2)) (h : i ≠ first n) : (pred i).val = i.val - 1 := by
  have : i.val ≠ 0 := fun e => h (Fin.ext e)
  simp only [pred]
  have := i.isLt
  rw [show i.val + n + 1 = (i.val - 1) + (n + 2) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem pred_first (n : Nat) : (pred (first n)).val = n + 1 := by
  simp [pred, first]

theorem back_ne {m : Nat} (x : Fin (m + 2)) : back x ≠ x := by
  intro h
  have e := congrArg Fin.val h
  have lt := x.isLt
  simp only [back] at e
  by_cases hx : x.val = 0
  · rw [hx, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at e
    omega
  · rw [show x.val + m + 1 = (x.val - 1) + (m + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem back_next {m : Nat} (x : Fin (m + 2)) : back (next x) = x := by
  apply Fin.ext
  have lt := x.isLt
  show ((x.val + 1) % (m + 2) + m + 1) % (m + 2) = x.val
  by_cases hx : x.val + 1 = m + 2
  · rw [hx, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show x.val + 1 < m + 2 by omega),
      show x.val + 1 + m + 1 = x.val + (m + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt lt]

theorem all_equal_of_still {n m : Nat} (c : State n m)
    (still : ∀ i : Fin (n + 2), i ≠ first n → c i = c (pred i)) : ∀ j, c j = c (first n) := by
  intro ⟨j, hj⟩
  induction j with
  | zero => rfl
  | succ k ih =>
    have ne : (⟨k + 1, hj⟩ : Fin (n + 2)) ≠ first n := by simp [first, Fin.ext_iff]
    rw [still _ ne]
    have : pred (⟨k + 1, hj⟩ : Fin (n + 2)) = ⟨k, by omega⟩ := Fin.ext (by rw [pred_val _ ne]; rfl)
    rw [this]
    exact ih (by omega)

theorem enabled {n m : Nat} (c : State n m) (h : ¬ unique c) : ∃ a, step c a ≠ c := by
  apply Classical.byContradiction
  intro none
  apply h
  right
  apply all_equal_of_still
  intro i hi
  apply Classical.byContradiction
  intro differ
  apply none
  refine ⟨.passToken i, fun same => differ ?_⟩
  have := congrFun same i
  simp only [step, hi, ne_eq, not_false_eq_true, differ, and_self, ite_true] at this
  exact this.symm

theorem first_ne_of_lt {n : Nat} {i j : Fin (n + 2)} (h : j < i) : i ≠ first n := by
  intro e; subst e; exact absurd h (by simp [first, Fin.lt_def])

theorem pred_lt {n : Nat} {i : Fin (n + 2)} (h : i ≠ first n) : pred i < i := by
  rw [Fin.lt_def, pred_val _ h]
  have : i.val ≠ 0 := fun e => h (Fin.ext e)
  omega

theorem closed {n m : Nat} (c : State n m) (a : Action n) (h : unique c) :
    unique (step c a) := by
  rcases h with ⟨i, before, after⟩ | same
  · have hi : i ≠ first n := by
      intro e
      exact back_ne (c (first n)) (after (first n) (by rw [e]; exact Fin.le_refl _)).symm
    cases a with
    | createToken =>
      have last : c (pred (first n)) = back (c (first n)) := by
        apply after
        rw [Fin.le_def, pred_first]
        omega
      have : ¬ c (first n) = c (pred (first n)) := by
        rw [last]; exact fun e => back_ne _ e.symm
      simp only [step, this, ite_false]
      exact Or.inl ⟨i, before, after⟩
    | passToken k =>
      by_cases hk : k = i
      · subst hk
        have prev : c (pred k) = c (first n) := before _ (pred_lt hi)
        have differ : c k ≠ c (pred k) := by
          rw [after k (Fin.le_refl _), prev]; exact back_ne _
        simp only [step, hi, ne_eq, not_false_eq_true, differ, and_self, ite_true]
        have keep : (if first n = k then c (pred k) else c (first n)) = c (first n) := by
          simp [Ne.symm hi]
        by_cases top : k.val + 1 < n + 2
        · left
          refine ⟨⟨k.val + 1, top⟩, fun j hj => ?_, fun j hj => ?_⟩
          · dsimp only; rw [keep]
            by_cases e : j = k
            · simp [e, prev]
            · simp only [e, ite_false]
              apply before
              rw [Fin.lt_def] at hj ⊢
              have : j.val ≠ k.val := fun v => e (Fin.ext v)
              simp at hj
              omega
          · dsimp only; rw [keep]
            have e : j ≠ k := by
              intro v; subst v; rw [Fin.le_def] at hj; simp at hj; omega
            simp only [e, ite_false]
            apply after
            rw [Fin.le_def] at hj ⊢
            simp at hj
            omega
        · right
          intro j
          dsimp only
          rw [keep]
          by_cases e : j = k
          · simp [e, prev]
          · simp only [e, ite_false]
            apply before
            rw [Fin.lt_def]
            have : j.val ≠ k.val := fun v => e (Fin.ext v)
            have := j.isLt
            omega
      · have still : ¬ (k ≠ first n ∧ c k ≠ c (pred k)) := by
          rintro ⟨hf, differ⟩
          apply differ
          by_cases lt : k < i
          · rw [before k lt, before _ (Nat.lt_trans (pred_lt hf) lt)]
          · have ge : i < k := by
              rw [Fin.lt_def] at lt ⊢
              have : k.val ≠ i.val := fun v => hk (Fin.ext v)
              omega
            have pk : i ≤ pred k := by
              rw [Fin.le_def, pred_val _ hf]
              rw [Fin.lt_def] at ge
              omega
            rw [after k (Fin.le_of_lt ge), after _ pk]
        simp only [step, still, ite_false]
        exact Or.inl ⟨i, before, after⟩
  · cases a with
    | createToken =>
      have go : c (first n) = c (pred (first n)) := (same _).symm
      simp only [step, go, ite_true]
      left
      refine ⟨⟨1, by omega⟩, fun j hj => ?_, fun j hj => ?_⟩
      · have : j = first n := by
          apply Fin.ext
          rw [Fin.lt_def] at hj
          simp [first]
          simp at hj
          omega
        simp [this]
      · have : j ≠ first n := by
          intro e; subst e; rw [Fin.le_def] at hj; simp [first] at hj
        simp only [this, ite_false, ite_true, back_next]
        rw [same j, same (pred (first n))]
    | passToken k =>
      have still : ¬ (k ≠ first n ∧ c k ≠ c (pred k)) := by
        rintro ⟨_, differ⟩
        exact differ (by rw [same k, same (pred k)])
      simp only [step, still, ite_false]
      exact Or.inr same


def lead (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | k + 1 => if lead P k = k ∧ P k then k + 1 else lead P k

theorem lead_le_self (P : Nat → Prop) [DecidablePred P] (k : Nat) : lead P k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih => simp only [lead]; split <;> omega

theorem lead_le_succ (P : Nat → Prop) [DecidablePred P] (k : Nat) : lead P k ≤ lead P (k + 1) := by
  simp only [lead]; split <;> omega

theorem lead_eq_iff (P : Nat → Prop) [DecidablePred P] (k : Nat) :
    lead P k = k ↔ ∀ d, d < k → P d := by
  induction k with
  | zero => simp [lead]
  | succ k ih =>
    simp only [lead]
    split
    · rename_i h
      refine ⟨fun _ d hd => ?_, fun _ => rfl⟩
      by_cases e : d = k
      · exact e ▸ h.2
      · exact (ih.mp h.1) d (by omega)
    · rename_i h
      have := lead_le_self P k
      refine ⟨fun e => by omega, fun all => absurd ⟨ih.mpr fun d hd => all d (by omega),
        all k (by omega)⟩ h⟩

theorem lead_le_of_not (P : Nat → Prop) [DecidablePred P] {d : Nat} (h : ¬ P d) (k : Nat) :
    lead P k ≤ d := by
  induction k with
  | zero => exact Nat.zero_le d
  | succ k ih =>
    simp only [lead]
    split
    · rename_i hk
      have all := (lead_eq_iff P k).mp hk.1
      by_cases lt : d < k
      · exact absurd (all d lt) h
      · by_cases e : d = k
        · exact absurd (e ▸ hk.2) h
        · omega
    · exact ih

theorem lead_succ_of_not (P : Nat → Prop) [DecidablePred P] {k : Nat}
    (h : ¬ (lead P k = k ∧ P k)) : lead P (k + 1) = lead P k := by
  simp only [lead]
  split
  · exact absurd ‹_› h
  · rfl

theorem lead_mono (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ d, Q d → P d) (k : Nat) : lead Q k ≤ lead P k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    by_cases hq : lead Q k = k ∧ Q k
    · have all := (lead_eq_iff Q k).mp hq.1
      have : lead P (k + 1) = k + 1 := (lead_eq_iff P (k + 1)).mpr fun d hd => by
        by_cases e : d = k
        · exact h d (e ▸ hq.2)
        · exact h d (all d (by omega))
      have := lead_le_self Q (k + 1)
      omega
    · rw [lead_succ_of_not Q hq]
      have := lead_le_succ P k
      omega

theorem lead_shift (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] (zero : P 0)
    (h : ∀ d, Q d → P (d + 1)) (k : Nat) : lead Q k + 1 ≤ lead P (k + 1) := by
  induction k with
  | zero => simp [lead, zero]
  | succ k ih =>
    by_cases hq : lead Q k = k ∧ Q k
    · have all := (lead_eq_iff Q k).mp hq.1
      have : lead P (k + 1 + 1) = k + 1 + 1 := (lead_eq_iff P (k + 1 + 1)).mpr fun d hd => by
        cases d with
        | zero => exact zero
        | succ d =>
          by_cases e : d = k
          · exact h d (e ▸ hq.2)
          · exact h d (all d (by omega))
      have := lead_le_self Q (k + 1)
      omega
    · rw [lead_succ_of_not Q hq]
      have := lead_le_succ P (k + 1)
      omega


theorem lead_prefix (P : Nat → Prop) [DecidablePred P] :
    ∀ K d, d < lead P K → P d
  | 0, d, h => absurd h (Nat.not_lt_zero d)
  | K + 1, d, h => by
    by_cases hk : lead P K = K ∧ P K
    · have all := (lead_eq_iff P K).mp hk.1
      have e : lead P (K + 1) = K + 1 := (lead_eq_iff P (K + 1)).mpr fun d hd => by
        by_cases e : d = K
        · exact e ▸ hk.2
        · exact all d (by omega)
      exact (lead_eq_iff P (K + 1)).mp e d (by omega)
    · rw [lead_succ_of_not P hk] at h
      exact lead_prefix P K d h

theorem lead_le_lead (P : Nat → Prop) [DecidablePred P] {k : Nat} :
    ∀ {k'}, k ≤ k' → lead P k ≤ lead P k'
  | 0, h => by rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | k' + 1, h => by
    by_cases e : k = k' + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (lead_le_lead P (by omega)) (lead_le_succ P k')

theorem le_lead (P : Nat → Prop) [DecidablePred P] {L K : Nat} (h : L ≤ K)
    (all : ∀ d, d < L → P d) : L ≤ lead P K := by
  have := (lead_eq_iff P L).mpr all
  have := lead_le_lead P h
  omega

theorem length_le_of_sub {α : Type} [DecidableEq α] :
    ∀ (l l' : List α), l.Nodup → (∀ x, x ∈ l → x ∈ l') → l.length ≤ l'.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l', nd, sub => by
    have ⟨notin, nd'⟩ := List.nodup_cons.mp nd
    have mem : a ∈ l' := sub a (List.mem_cons.mpr (Or.inl rfl))
    have := length_le_of_sub l (l'.erase a) nd' fun x hx => by
      have ne : x ≠ a := fun e => notin (e ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (sub x (List.mem_cons.mpr (Or.inr hx)))
    rw [List.length_erase_of_mem mem] at this
    have : 0 < l'.length := by
      cases l' with
      | nil => exact absurd mem (List.not_mem_nil)
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

open Classical in
noncomputable def len {n m : Nat} (c : State n m) : Nat :=
  lead (fun d => ∀ h : d < n + 2, c ⟨d, h⟩ = c (first n)) (n + 2)

def shift {m : Nat} (x : Fin (m + 2)) (k : Nat) : Fin (m + 2) :=
  ⟨(x.val + k) % (m + 2), Nat.mod_lt _ (by omega)⟩

def inB {n m : Nat} (c : State n m) (v : Fin (m + 2)) : Prop :=
  ∃ j : Fin (n + 2), len c ≤ j.val ∧ c j = v

open Classical in
noncomputable def off {n m : Nat} (c : State n m) : Nat :=
  lead (fun k => inB c (shift (c (first n)) k)) (m + 2)

theorem len_prefix {n m : Nat} (c : State n m) {d : Nat} (h : d < n + 2) (lt : d < len c) :
    c ⟨d, h⟩ = c (first n) := by
  classical
  exact lead_prefix _ _ d lt h

theorem len_pos {n m : Nat} (c : State n m) : 1 ≤ len c := by
  unfold len
  exact le_lead _ (by omega) fun d hd h => by
    have : d = 0 := by omega
    subst this; rfl

theorem len_lt {n m : Nat} (c : State n m) (h : ¬ unique c) : len c < n + 2 := by
  have le : len c ≤ n + 2 := lead_le_self _ _
  apply Classical.byContradiction
  intro ge
  apply h
  right
  intro ⟨j, hj⟩
  exact len_prefix c hj (by omega)

theorem shift_zero {m : Nat} (x : Fin (m + 2)) : shift x 0 = x :=
  Fin.ext (by simp [shift, Nat.mod_eq_of_lt x.isLt])

theorem shift_next {m : Nat} (x : Fin (m + 2)) (d : Nat) : shift (next x) d = shift x (d + 1) := by
  apply Fin.ext
  show ((x.val + 1) % (m + 2) + d) % (m + 2) = (x.val + (d + 1)) % (m + 2)
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]

theorem shift_onto {m : Nat} (x v : Fin (m + 2)) :
    shift x ((v.val + (m + 2) - x.val) % (m + 2)) = v := by
  apply Fin.ext
  have := x.isLt
  have := v.isLt
  show (x.val + (v.val + (m + 2) - x.val) % (m + 2)) % (m + 2) = v.val
  rw [Nat.add_mod_mod, show x.val + (v.val + (m + 2) - x.val) = v.val + (m + 2) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

theorem off_lt {n m : Nat} (le : n ≤ m) (c : State n m) : off c < m + 2 := by
  classical
  apply Classical.byContradiction
  intro ge
  have full : off c = m + 2 := by
    have := lead_le_self (fun k => inB c (shift (c (first n)) k)) (m + 2)
    unfold off at ge ⊢
    omega
  have all := (lead_eq_iff _ _).mp full
  have every : ∀ v : Fin (m + 2), inB c v := fun v => by
    have := all _ (Nat.mod_lt (v.val + (m + 2) - (c (first n)).val) (show 0 < m + 2 by omega))
    rwa [shift_onto] at this
  have := length_le_of_sub (List.finRange (m + 2))
    ((List.finRange (n + 1)).map fun j => c ⟨j.val + 1, by omega⟩) (List.nodup_finRange _)
    fun v _ => by
      obtain ⟨j, hj, e⟩ := every v
      have := len_pos c
      refine List.mem_map.mpr ⟨⟨j.val - 1, by omega⟩, List.mem_finRange _, ?_⟩
      rw [← e]
      congr 1
      apply Fin.ext
      show j.val - 1 + 1 = j.val
      omega
  simp only [List.length_finRange, List.length_map] at this
  omega

theorem inB_create {n m : Nat} (c c' : State n m) (h : ¬ unique c)
    (g : c (first n) = c (pred (first n)))
    (same : ∀ j, j ≠ first n → c' j = c j) (v : Fin (m + 2)) (hv : inB c' v) : inB c v := by
  obtain ⟨j, hj, e⟩ := hv
  have ne : j ≠ first n := by
    intro z; have := len_pos c'; rw [z] at hj; simp [first] at hj; omega
  rw [same j ne] at e
  by_cases lt : j.val < len c
  · have : c j = c (first n) := len_prefix c j.isLt lt
    refine ⟨pred (first n), ?_, ?_⟩
    · rw [pred_first]; have := len_lt c h; omega
    · rw [← e, this, g]
  · exact ⟨j, by omega, e⟩

theorem off_create {n m : Nat} (le : n ≤ m) (c : State n m) (h : ¬ unique c)
    (g : c (first n) = c (pred (first n))) :
    off (step c .createToken) + 1 ≤ off c := by
  classical
  let c' := step c .createToken
  have def' : c' = fun j => if j = first n then next (c (pred (first n))) else c j := by
    show step c .createToken = _
    simp only [step, g, ite_true]
  have same : ∀ j, j ≠ first n → c' j = c j := fun j ne => by rw [def']; simp [ne]
  have top : c' (first n) = next (c (first n)) := by rw [def']; simp [g]
  have zero : inB c (shift (c (first n)) 0) := by
    rw [shift_zero]
    refine ⟨pred (first n), ?_, g.symm⟩
    rw [pred_first]; have := len_lt c h; omega
  have moves : ∀ d, inB c' (shift (c' (first n)) d) → inB c (shift (c (first n)) (d + 1)) :=
    fun d hd => by
      rw [top, shift_next] at hd
      exact inB_create c c' h g same _ hd
  have shifted : lead (fun k => inB c' (shift (c' (first n)) k)) (m + 1) + 1 ≤
      lead (fun k => inB c (shift (c (first n)) k)) (m + 2) :=
    lead_shift (fun k => inB c (shift (c (first n)) k))
      (fun k => inB c' (shift (c' (first n)) k)) zero moves (m + 1)
  have bound := off_lt le c'
  have stays : lead (fun k => inB c' (shift (c' (first n)) k)) (m + 2) =
      lead (fun k => inB c' (shift (c' (first n)) k)) (m + 1) := by
    apply lead_succ_of_not
    intro both
    have := (lead_eq_iff _ _).mp both.1
    have full : lead (fun k => inB c' (shift (c' (first n)) k)) (m + 2) = m + 2 :=
      (lead_eq_iff _ _).mpr fun d hd => by
        by_cases e : d = m + 1
        · exact e ▸ both.2
        · exact this d (by omega)
    unfold off at bound
    omega
  unfold off
  show lead (fun k => inB c' (shift (c' (first n)) k)) (m + 2) + 1 ≤ _
  omega

theorem pass_facts {n m : Nat} (c c' : State n m) (i : Fin (n + 2)) (hi : i ≠ first n)
    (differ : c i ≠ c (pred i)) (same : ∀ j, j ≠ i → c' j = c j) :
    len c ≤ i.val ∧ len c ≤ len c' ∧ c' (first n) = c (first n) := by
  classical
  have ifirst : first n ≠ i := fun e => hi e.symm
  have top : c' (first n) = c (first n) := same _ ifirst
  have ge : len c ≤ i.val := by
    apply Classical.byContradiction
    intro lt
    have p := pred_val i hi
    have nz : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have a1 : c i = c (first n) := len_prefix c i.isLt (by omega)
    have a2 : c (pred i) = c (first n) := by
      rw [show pred i = ⟨i.val - 1, by omega⟩ from Fin.ext p]
      exact len_prefix c (d := i.val - 1) (by omega) (by omega)
    exact differ (a1.trans a2.symm)
  refine ⟨ge, ?_, top⟩
  show len c ≤ lead (fun d => ∀ h : d < n + 2, c' ⟨d, h⟩ = c' (first n)) (n + 2)
  apply le_lead _ (show len c ≤ n + 2 from lead_le_self _ _)
  intro d hd h
  have ne : (⟨d, h⟩ : Fin (n + 2)) ≠ i := by
    intro e
    have v : d = i.val := by rw [← e]
    omega
  rw [same _ ne, top]
  exact len_prefix c h hd

theorem off_pass {n m : Nat} (c c' : State n m) (i : Fin (n + 2)) (hi : i ≠ first n)
    (differ : c i ≠ c (pred i)) (at_i : c' i = c (pred i)) (same : ∀ j, j ≠ i → c' j = c j) :
    off c' ≤ off c := by
  classical
  obtain ⟨ge, grow, top⟩ := pass_facts c c' i hi differ same
  have p := pred_val i hi
  have nz : i.val ≠ 0 := fun e => hi (Fin.ext e)
  have sub : ∀ v, inB c' v → inB c v := fun v ⟨j, hj, e⟩ => by
    by_cases ji : j = i
    · subst ji
      by_cases eq : j.val = len c
      · exfalso
        have more : len c + 1 ≤ len c' := by
          show len c + 1 ≤ lead (fun d => ∀ h : d < n + 2, c' ⟨d, h⟩ = c' (first n)) (n + 2)
          apply le_lead _ (by omega)
          intro d hd h
          by_cases dl : d < len c
          · have ne : (⟨d, h⟩ : Fin (n + 2)) ≠ j := by
              intro e
              have v : d = j.val := by rw [← e]
              omega
            rw [same _ ne, top]
            exact len_prefix c h dl
          · have : (⟨d, h⟩ : Fin (n + 2)) = j := Fin.ext (by simp; omega)
            rw [this, at_i, top, show pred j = ⟨j.val - 1, by omega⟩ from Fin.ext p]
            exact len_prefix c (by omega) (by have := len_pos c; omega)
        omega
      · refine ⟨pred j, ?_, ?_⟩
        · rw [p]; omega
        · rw [← e, at_i]
    · exact ⟨j, by omega, by rw [← e, same j ji]⟩
  unfold off
  rw [top]
  exact lead_mono _ _ (fun k => sub _) _

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_swap (f g : Nat → Nat) (i : Nat) (agree : ∀ d, d ≠ i → d ≠ i + 1 → f d = g d) :
    ∀ K, i + 2 ≤ K → sumTo f K + g i + g (i + 1) = sumTo g K + f i + f (i + 1)
  | 0, h => absurd h (by omega)
  | K + 1, h => by
    simp only [sumTo]
    by_cases top : i + 2 ≤ K
    · have := sumTo_swap f g i agree K top
      have := agree K (by omega) (by omega)
      omega
    · have below : ∀ k, k ≤ i → sumTo f k = sumTo g k := by
        intro k
        induction k with
        | zero => intro; rfl
        | succ k ih =>
          intro hk
          simp only [sumTo]
          rw [ih (by omega), agree k (by omega) (by omega)]
      have e : K = i + 1 := by omega
      subst e
      simp only [sumTo]
      rw [below i (Nat.le_refl i)]
      omega

theorem sumTo_le (f : Nat → Nat) (b : Nat) (h : ∀ d, f d ≤ b) : ∀ K, sumTo f K ≤ K * b
  | 0 => by simp [sumTo]
  | K + 1 => by
    simp only [sumTo, Nat.succ_mul]
    have := sumTo_le f b h K
    have := h K
    omega

def flag {n m : Nat} (c : State n m) (d : Nat) : Nat :=
  if h : 0 < d ∧ d < n + 2 then
    (if c ⟨d, h.2⟩ = c ⟨d - 1, by omega⟩ then 0 else n + 2 - d)
  else 0

def weight {n m : Nat} (c : State n m) : Nat := sumTo (flag c) (n + 3)

theorem flag_le {n m : Nat} (c : State n m) (d : Nat) : flag c d ≤ n + 2 := by
  unfold flag
  split
  · split <;> omega
  · omega

theorem weight_pass {n m : Nat} (c c' : State n m) (i : Fin (n + 2)) (hi : i ≠ first n)
    (differ : c i ≠ c (pred i)) (at_i : c' i = c (pred i)) (same : ∀ j, j ≠ i → c' j = c j) :
    weight c' < weight c := by
  have p := pred_val i hi
  have nz : i.val ≠ 0 := fun e => hi (Fin.ext e)
  have pe : pred i = ⟨i.val - 1, by omega⟩ := Fin.ext p
  have agree : ∀ d, d ≠ i.val → d ≠ i.val + 1 → flag c' d = flag c d := fun d d1 d2 => by
    unfold flag
    split
    · rename_i h
      have n1 : (⟨d, h.2⟩ : Fin (n + 2)) ≠ i := fun e => d1 (by rw [← e])
      have n2 : (⟨d - 1, by omega⟩ : Fin (n + 2)) ≠ i := fun e => by
        have : d - 1 = i.val := by rw [← e]
        omega
      rw [same _ n1, same _ n2]
    · rfl
  have old : flag c i.val = n + 2 - i.val := by
    unfold flag
    rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, i.isLt⟩)]
    have : ¬ c ⟨i.val, i.isLt⟩ = c ⟨i.val - 1, by omega⟩ := by rw [← pe]; exact differ
    rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
  have now : flag c' i.val = 0 := by
    unfold flag
    rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, i.isLt⟩)]
    have n2 : (⟨i.val - 1, by omega⟩ : Fin (n + 2)) ≠ i := fun e => by
      have : i.val - 1 = i.val := congrArg Fin.val e
      omega
    have : c' ⟨i.val, i.isLt⟩ = c' ⟨i.val - 1, by omega⟩ := by
      rw [same _ n2, ← pe]; exact at_i
    rw [ite_eq_left_of_eq_true _ _ (eq_true this)]
  have next' : flag c' (i.val + 1) ≤ n + 2 - (i.val + 1) := by
    unfold flag
    split
    · split <;> omega
    · omega
  have := sumTo_swap (flag c') (flag c) i.val agree (n + 3) (by have := i.isLt; omega)
  unfold weight
  have := i.isLt
  omega

noncomputable def μ {n m : Nat} (c : State n m) : Nat :=
  off c * ((n + 3) * (n + 2) + 1) + weight c

theorem weight_le {n m : Nat} (c : State n m) : weight c ≤ (n + 3) * (n + 2) :=
  sumTo_le _ _ (flag_le c) _

theorem drops {n m : Nat} (le : n ≤ m) (c : State n m) (a : Action n) (h : ¬ unique c)
    (moved : step c a ≠ c) : μ (step c a) < μ c := by
  have w := weight_le (step c a)
  unfold μ
  cases a with
  | createToken =>
    by_cases g : c (first n) = c (pred (first n))
    · have o := off_create le c h g
      have := Nat.mul_le_mul_right ((n + 3) * (n + 2) + 1) o
      rw [Nat.succ_mul] at this
      omega
    · exact absurd (by simp only [step, g, ite_false]) moved
  | passToken i =>
    by_cases g : i ≠ first n ∧ c i ≠ c (pred i)
    · have at_i : step c (.passToken i) i = c (pred i) := by simp [step, g]
      have same : ∀ j, j ≠ i → step c (.passToken i) j = c j := fun j ne => by
        simp [step, g, ne]
      have o := off_pass c _ i g.1 g.2 at_i same
      have := Nat.mul_le_mul_right ((n + 3) * (n + 2) + 1) o
      have := weight_pass c _ i g.1 g.2 at_i same
      omega
    · exact absurd (by simp only [step, g, ite_false]) moved

theorem stab_any.holds : stab_any := fun _ _ le =>
  Temporal.stable_of_measure (inv := fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun s a _ p => closed s a p) (fun s _ p => enabled s p) μ
    (fun s a _ p moved => drops le s a p moved)

end TokenRingAny
