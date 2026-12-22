namespace EtcdRaft

def Quorum (s : State) (P : Nat → Prop) : Prop := ∃ q, quorum s.voters q = true ∧ ∀ v ∈ q, P v

theorem meet {m a b : List Nat} (ha : quorum m a = true) (hb : quorum m b = true) :
    ∃ x, x ∈ a ∧ x ∈ b := by
  simp only [quorum, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at ha hb
  apply Classical.byContradiction
  intro apart
  have d : (a ++ b).Nodup :=
    List.nodup_append.mpr ⟨ha.1.1, hb.1.1, fun x xa y yb e => apart ⟨x, xa, e ▸ yb⟩⟩
  have := d.length_le_of_subset (l₂ := m) fun x hx =>
    (List.mem_append.mp hx).elim (ha.1.2 x) (hb.1.2 x)
  simp only [List.length_append] at this
  omega

def has (s : State) (u k t : Nat) : Prop := k ≤ s.size u ∧ s.entry u k = t

def lost (s : State) (t k below : Nat) : Prop :=
  ∃ u, t < u ∧ u < below ∧ s.led u ≠ 0 ∧ ¬ has s u k t

def newer (s : State) (c u t k : Nat) : Prop :=
  t < s.askedLast c u ∨ s.askedLast c u = t ∧ k ≤ s.askedLen c u

structure Votes (s : State) : Prop where
  voter : ∀ v c t, s.granted v c t = true → c ≠ 0 ∧ t ≤ s.term v ∧
    t ≤ s.term c ∧ (t = s.term v → s.vote v = c)
  unique : ∀ v c d t, s.granted v c t = true → s.granted v d t = true → c = d
  elected : ∀ t, s.led t ≠ 0 → Quorum s (fun v => s.granted v (s.led t) t = true) ∧
    t ≤ s.term (s.led t) ∧ (s.term (s.led t) = t → s.role (s.led t) ≠ .candidate)
  leader : ∀ n, s.role n = .leader → n ≠ 0 ∧ s.led (s.term n) = n
  candidate : ∀ n, s.role n = .candidate → n ≠ 0 ∧ 0 < s.term n ∧
    s.askedLen n (s.term n) = s.len n ∧ s.askedLast n (s.term n) = s.log n (s.len n) ∧
    s.log n (s.len n) < s.term n
  zero : s.led 0 = 0
  fresh : s.voters = [] → (∀ n, s.role n = .follower) ∧ (∀ t, s.led t = 0) ∧
    (∀ n, s.len n = 0 ∧ s.commit n = 0) ∧ (∀ n i, s.log n i = 0) ∧ (∀ t i, s.entry t i = 0) ∧
    (∀ t, s.size t = 0) ∧ (∀ v t k, s.acked v t k = false) ∧ ∀ t k, s.chosen t k = false

structure Logs (s : State) : Prop where
  entry : ∀ t i, s.led t ≠ 0 → i ≤ s.size t →
    s.entry t i ≤ t ∧ (s.entry t i = 0 ∨ s.led (s.entry t i) ≠ 0) ∧ i ≤ s.size (s.entry t i) ∧
    ∀ j, j ≤ i → s.entry t j = s.entry (s.entry t i) j
  order : ∀ t i j, s.led t ≠ 0 → j ≤ i → i ≤ s.size t → s.entry t j ≤ s.entry t i
  log : ∀ n i, i ≤ s.len n →
    s.log n i ≤ s.term n ∧ (s.log n i = 0 ∨ s.led (s.log n i) ≠ 0) ∧ i ≤ s.size (s.log n i) ∧
    ∀ j, j ≤ i → s.log n j = s.entry (s.log n i) j
  lead : ∀ n, s.role n = .leader → s.len n = s.size (s.term n) ∧
    ∀ i, i ≤ s.len n → s.log n i = s.entry (s.term n) i
  base : (∀ i, s.entry 0 i = 0) ∧ (∀ n, s.size 0 ≤ s.len n) ∧
    (∀ t, s.led t ≠ 0 → s.size 0 ≤ s.size t) ∧ (∀ n i, i ≤ s.size 0 → s.log n i = 0) ∧
    ∀ t i, i ≤ s.size 0 → s.entry t i = 0

structure Acks (s : State) : Prop where
  acked : ∀ v t k, s.acked v t k = true → s.led t ≠ 0 ∧ k ≤ s.size t ∧ t ≤ s.term v
  kept : ∀ v t k, s.acked v t k = true → s.entry t k = t →
    (k ≤ s.len v ∧ s.log v k = t) ∨ lost s t k (s.term v + 1)
  asked : ∀ v c u t k, s.granted v c u = true → s.led u = 0 → s.acked v t k = true → t < u →
    s.entry t k = t → newer s c u t k ∨ lost s t k u
  won : ∀ u, s.led u ≠ 0 → Quorum s fun v => u ≤ s.term v ∧
    ∀ t k, s.acked v t k = true → t < u →
    s.entry t k = t → newer s (s.led u) u t k ∨ lost s t k u
  first : ∀ u, s.led u ≠ 0 → s.askedLen (s.led u) u ≤ s.size u ∧
    s.entry u (s.askedLen (s.led u) u) = s.askedLast (s.led u) u ∧ s.askedLast (s.led u) u < u
  chosen : ∀ t k, s.chosen t k = true → s.led t ≠ 0 ∧ s.entry t k = t ∧
    Quorum s fun v => s.acked v t k = true
  now : ∀ v k, s.acked v (s.term v) k = true →
    k ≤ s.len v ∧ s.log v k = s.entry (s.term v) k

def Commits (s : State) : Prop := ∀ n, s.commit n ≤ s.size 0 ∨
  ∃ t k, s.chosen t k = true ∧ s.commit n ≤ k ∧ t ≤ s.term n ∧ s.commit n ≤ s.len n ∧
    s.log n (s.commit n) = s.entry t (s.commit n)

structure Good (s : State) : Prop where
  votes : Votes s
  logs : Logs s
  acks : Acks s
  commits : Commits s

theorem complete {s : State} (v : Votes s) (l : Logs s) (a : Acks s) {t k : Nat}
    (h : s.chosen t k = true) : ∀ u, t ≤ u → s.led u ≠ 0 → has s u k t := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro le led
    obtain ⟨ledT, own, qa, ma, all⟩ := a.chosen t k h
    by_cases same : t = u
    · subst same
      obtain ⟨w, wa, _⟩ := meet ma ma
      exact ⟨(a.acked w t k (all w wa)).2.1, own⟩
    have lt : t < u := by omega
    obtain ⟨qw, mw, won⟩ := a.won u led
    obtain ⟨w, wa, ww⟩ := meet ma mw
    have first := a.first u led
    have old := l.entry u _ led first.1
    rcases (won w ww).2 t k (all w wa) lt own with new | ⟨x, tx, xu, ledx, no⟩
    · have pos : 0 < t := Nat.pos_of_ne_zero fun e => ledT (e ▸ v.zero)
      rw [first.2.1] at old
      rcases new with new | ⟨new, len⟩
      · have ledl : s.led (s.askedLast (s.led u) u) ≠ 0 := by
          rcases old.2.1 with z | z
          · omega
          · exact z
        have there := ih _ first.2.2 (by omega) ledl
        have long : k ≤ s.askedLen (s.led u) u := by
          apply Classical.byContradiction
          intro short
          have := l.order _ k (s.askedLen (s.led u) u) ledl (by omega) there.1
          have e := old.2.2.2 _ (Nat.le_refl _)
          rw [first.2.1] at e
          have := there.2
          omega
        exact ⟨by omega, (old.2.2.2 k long).trans there.2⟩
      · rw [new] at old
        exact ⟨by omega, (old.2.2.2 k len).trans own⟩
    · exact absurd (ih x xu (by omega) ledx) no

theorem prefix_of {s : State} (g : Good s) {n t k i : Nat} (ch : s.chosen t k = true)
    (ck : s.commit n ≤ k) (kl : s.commit n ≤ s.len n)
    (e : s.log n (s.commit n) = s.entry t (s.commit n)) (hi : i ≤ s.commit n) :
    s.log n i = s.entry t i := by
  obtain ⟨led, _, q, mq, all⟩ := g.acks.chosen t k ch
  obtain ⟨w, wq, _⟩ := meet mq mq
  have ks := (g.acks.acked w t k (all w wq)).2.1
  rw [(g.logs.log n _ kl).2.2.2 i hi, (g.logs.entry t _ led (Nat.le_trans ck ks)).2.2.2 i hi, e]

theorem agree {s : State} (g : Good s) {a b : Nat} (i : Nat) (ha : i ≤ s.commit a)
    (hb : i ≤ s.commit b) : s.log a i = s.log b i := by
  have zero := g.logs.base.2.2.2.1
  rcases g.commits a with low | ⟨t, k, ch, ck, _, kl, kt⟩
  · rw [zero a i (by omega), zero b i (by omega)]
  rcases g.commits b with low | ⟨t', k', ch', ck', _, kl', kt'⟩
  · rw [zero a i (by omega), zero b i (by omega)]
  rw [prefix_of g ch ck kl kt ha, prefix_of g ch' ck' kl' kt' hb]
  have led := (g.acks.chosen t k ch).1
  have led' := (g.acks.chosen t' k' ch').1
  rcases Nat.le_total t t' with le | le
  · have h := complete g.votes g.logs g.acks ch t' le led'
    rw [(g.logs.entry t' k led' h.1).2.2.2 i (by omega), h.2]
  · have h := complete g.votes g.logs g.acks ch' t le led
    rw [(g.logs.entry t k' led h.1).2.2.2 i (by omega), h.2]

theorem open_term {s : State} (v : Votes s) {n : Nat} {q : List Nat} (c : s.role n = .candidate)
    (m : quorum s.voters q = true) (all : q.all (fun x => s.granted x n (s.term n)) = true) :
    s.led (s.term n) = 0 := by
  apply Classical.byContradiction
  intro led
  obtain ⟨⟨p, mp, pall⟩, _, role⟩ := v.elected _ led
  obtain ⟨x, xp, xq⟩ := meet mp m
  have same := v.unique x _ _ _ (pall x xp) (List.all_eq_true.mp all x xq)
  rw [same] at role
  exact role rfl c

theorem led_later {s : State} (v : Votes s) {n : Nat} (r : s.role n = .leader) : s.term n ≠ 0 := by
  intro z
  have := v.leader n r
  rw [z, v.zero] at this
  exact this.1 this.2.symm

theorem lost_keeps {s s' : State} {t k b : Nat}
    (led : ∀ u, s.led u ≠ 0 → s'.led u ≠ 0)
    (keeps : ∀ u, t < u → s.led u ≠ 0 → ¬ has s u k t → ¬ has s' u k t)
    (h : lost s t k b) : lost s' t k b := by
  obtain ⟨u, tu, ub, l, no⟩ := h
  exact ⟨u, tu, ub, led u l, keeps u tu l no⟩

theorem lost_frame {s s' : State} {t k b T : Nat} (free : s.led T = 0)
    (led : ∀ u, u ≠ T → s'.led u = s.led u) (size : ∀ u, u ≠ T → s'.size u = s.size u)
    (entry : ∀ u, u ≠ T → ∀ i, s'.entry u i = s.entry u i)
    (h : lost s t k b) : lost s' t k b := by
  obtain ⟨u, tu, ub, l, no⟩ := h
  have x : u ≠ T := by intro x; rw [x] at l; exact l free
  refine ⟨u, tu, ub, by rw [led u x]; exact l, ?_⟩
  simpa only [has, size u x, entry u x] using no

theorem lost_mono {s : State} {t k b c : Nat} (le : b ≤ c) (h : lost s t k b) : lost s t k c := by
  obtain ⟨u, tu, ub, l, no⟩ := h
  exact ⟨u, tu, Nat.lt_of_lt_of_le ub le, l, no⟩

theorem start_votes (s s' : State) (h0 : Good s) (vs : List Nat) (sz : Nat)
    (e : s' = step s (.start vs sz)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact v1
  · subst e; exact v2
  · clear good v1 v2 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v4
  · clear good v1 v2 v3 v4 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v6
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem start_logs (s s' : State) (h0 : Good s) (vs : List Nat) (sz : Nat)
    (e : s' = step s (.start vs sz)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear good v1 v2 v3 v4 v5 v6 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem start_acks (s s' : State) (h0 : Good s) (vs : List Nat) (sz : Nat)
    (e : s' = step s (.start vs sz)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem start_commits (s s' : State) (h0 : Good s) (vs : List Nat) (sz : Nat)
    (e : s' = step s (.start vs sz)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7
  subst e
  try simp only [Quorum, has, lost, newer, last, Commits] at *
  grind (branches := 14) (instances := 4000)

theorem start_good (s s' : State) (g : Good s) (vs : List Nat) (sz : Nat)
    (e : s' = step s (.start vs sz)) : Good s' :=
  ⟨start_votes s s' g vs sz e,
    start_logs s s' g vs sz e,
    start_acks s s' g vs sz e,
    start_commits s s' g vs sz e⟩

theorem campaign_votes (s s' : State) (h0 : Good s) (c0 : Nat)
    (e : s' = step s (.campaign c0)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear good v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v2
  · clear good v1 v2 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v6 v7 l1 l2 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v6
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem campaign_logs (s s' : State) (h0 : Good s) (c0 : Nat)
    (e : s' = step s (.campaign c0)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact l1
  · subst e; exact l2
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact l5

theorem campaign_acks (s s' : State) (h0 : Good s) (c0 : Nat)
    (e : s' = step s (.campaign c0)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e
    intro v c u t k h led ack lt own'
    have := (v1 v c u h).2.2.1
    have x : ¬ (c = c0 ∧ u = s.term c0 + 1) := by
      rintro ⟨rfl, rfl⟩; omega
    refine (a3 v c u t k h led ack lt own').imp (fun h => ?_) id
    dsimp only [newer]
    rw [ite_eq_right x, ite_eq_right x]
    exact h
  · subst e
    intro u led
    have := (v3 u led).2.1
    have x : ¬ (s.led u = c0 ∧ u = s.term c0 + 1) := by
      rintro ⟨x, y⟩; rw [x] at this; omega
    obtain ⟨q, mq, h⟩ := a4 u led
    refine ⟨q, mq, fun v vq => ⟨?_, fun t k ack lt own' => ?_⟩⟩
    · have := (h v vq).1
      dsimp only
      split
      · rename_i z; subst z; omega
      · exact this
    · refine ((h v vq).2 t k ack lt own').imp (fun h => ?_) id
      dsimp only [newer]
      rw [ite_eq_right x, ite_eq_right x]
      exact h
  · clear good v2 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact a6
  · clear good v1 v2 v5 v6 v7 l1 l2 l3 l5 a2 a3 a4 a5 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem campaign_commits (s s' : State) (h0 : Good s) (c0 : Nat)
    (e : s' = step s (.campaign c0)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7
  subst e
  try simp only [Quorum, has, lost, newer, last, Commits] at *
  grind (branches := 14) (instances := 4000)

theorem campaign_good (s s' : State) (g : Good s) (c0 : Nat)
    (e : s' = step s (.campaign c0)) : Good s' :=
  ⟨campaign_votes s s' g c0 e,
    campaign_logs s s' g c0 e,
    campaign_acks s s' g c0 e,
    campaign_commits s s' g c0 e⟩

theorem follow_votes (s s' : State) (h0 : Good s) (n0 t0 : Nat)
    (e : s' = step s (.follow n0 t0)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear good v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v2
  · clear good v1 v2 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v6
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem follow_logs (s s' : State) (h0 : Good s) (n0 t0 : Nat)
    (e : s' = step s (.follow n0 t0)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact l1
  · subst e; exact l2
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact l5

theorem follow_acks (s s' : State) (h0 : Good s) (n0 t0 : Nat)
    (e : s' = step s (.follow n0 t0)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact a3
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact a5
  · subst e; exact a6
  · clear good v1 v2 v5 v6 v7 l1 l2 l3 l5 a2 a3 a4 a5 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem follow_commits (s s' : State) (h0 : Good s) (n0 t0 : Nat)
    (e : s' = step s (.follow n0 t0)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7
  subst e
  try simp only [Quorum, has, lost, newer, last, Commits] at *
  grind (branches := 14) (instances := 4000)

theorem follow_good (s s' : State) (g : Good s) (n0 t0 : Nat)
    (e : s' = step s (.follow n0 t0)) : Good s' :=
  ⟨follow_votes s s' g n0 t0 e,
    follow_logs s s' g n0 t0 e,
    follow_acks s s' g n0 t0 e,
    follow_commits s s' g n0 t0 e⟩

theorem grant_votes (s s' : State) (h0 : Good s) (v0 c0 t0 : Nat)
    (e : s' = step s (.grant v0 c0 t0)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear good v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v4
  · subst e; exact v5
  · subst e; exact v6
  · subst e; exact v7

theorem grant_logs (s s' : State) (h0 : Good s) (v0 c0 t0 : Nat)
    (e : s' = step s (.grant v0 c0 t0)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact l1
  · subst e; exact l2
  · subst e; exact l3
  · subst e; exact l4
  · subst e; exact l5

theorem grant_acks (s s' : State) (h0 : Good s) (v0 c0 t0 : Nat)
    (e : s' = step s (.grant v0 c0 t0)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact a1
  · subst e; exact a2
  · obtain ⟨c, same, tc, vote, log⟩ := guard
    subst e
    intro v d u t k h led ack lt own'
    dsimp only at h led ack own'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · rcases a2 v t k ack own' with ⟨kl, e⟩ | ⟨w, tw, wu, l, n⟩
      · left
        obtain ⟨a, b, sz, all⟩ := l3 v (s.len v) (Nat.le_refl _)
        have o1 := all k kl
        have o2 := all _ (Nat.le_refl _)
        have mono : t ≤ s.log v (s.len v) := by
          rcases b with z | l
          · have := l5.1 k
            rw [z, this] at o1
            omega
          · have := l2 _ _ k l kl sz
            omega
        simp only [newer, last] at log ⊢
        omega
      · right
        have : w ≠ u := by intro x; rw [x] at l; exact l led
        exact ⟨w, tw, by omega, l, n⟩
    · exact a3 v d u t k h led ack lt own'
  · subst e; exact a4
  · subst e; exact a5
  · subst e; exact a6
  · subst e; exact a7

theorem grant_commits (s s' : State) (h0 : Good s) (v0 c0 t0 : Nat)
    (e : s' = step s (.grant v0 c0 t0)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  subst e; exact cs

theorem grant_good (s s' : State) (g : Good s) (v0 c0 t0 : Nat)
    (e : s' = step s (.grant v0 c0 t0)) : Good s' :=
  ⟨grant_votes s s' g v0 c0 t0 e,
    grant_logs s s' g v0 c0 t0 e,
    grant_acks s s' g v0 c0 t0 e,
    grant_commits s s' g v0 c0 t0 e⟩

theorem lead_votes (s s' : State) (h0 : Good s) (n0 : Nat) (q0 : List Nat)
    (e : s' = step s (.lead n0 q0)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact v1
  · subst e; exact v2
  · clear good v1 v2 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    intro n
    have := v4 n
    dsimp only
    grind
  · clear good v1 v2 v3 v4 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v2 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem lead_logs (s s' : State) (h0 : Good s) (n0 : Nat) (q0 : List Nat)
    (e : s' = step s (.lead n0 q0)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    intro t i
    have o := l1 t i
    have m := l3 n0 i
    dsimp only
    by_cases e : t = s.term n0
    · subst e
      simp only [ite_true]
      intro _ le
      obtain ⟨a, b, c, d⟩ := m le
      refine ⟨a, ?_, ?_, ?_⟩ <;> grind
    · simp only [e, ite_false]
      intro led le
      obtain ⟨a, b, c, d⟩ := o led le
      refine ⟨a, ?_, ?_, ?_⟩ <;> grind
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    intro t i j
    have o := l2 t i j
    dsimp only
    by_cases e : t = s.term n0
    · subst e
      simp only [ite_true]
      intro _ ji le
      obtain ⟨a, b, c, d⟩ := l3 n0 i le
      rw [d j ji]
      rcases b with z | led
      · have := (l5.1 j)
        rw [z, this]; exact Nat.zero_le _
      · have e := d i (Nat.le_refl i)
        have := l2 _ i j led ji c
        rw [← e] at this
        exact this
    · simp only [e, ite_false]
      exact o
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    intro n i le
    obtain ⟨a, b, c, d⟩ := l3 n i le
    dsimp only
    by_cases x : s.log n i = s.term n0
    · rcases b with z | led
      · omega
      · rw [x] at led; exact absurd free led
    · simp only [x, ite_false]
      exact ⟨a, b, c, d⟩
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    intro n
    dsimp only
    by_cases x : n = n0
    · subst x; simp
    · simp only [x, ite_false]
      intro r
      have o := v4 n r
      have y : s.term n ≠ s.term n0 := by
        intro y; rw [y, free] at o; exact o.1 o.2.symm
      simp only [y, ite_false]
      exact l4 n r
  · clear good v2 v6 v7 l1 l2 l3 l4 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem lead_acks (s s' : State) (h0 : Good s) (n0 : Nat) (q0 : List Nat)
    (e : s' = step s (.lead n0 q0)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    intro v t k h
    have o := a1 v t k h
    have x : t ≠ s.term n0 := by intro x; rw [x] at o; exact o.1 free
    dsimp only
    simp only [x, ite_false]
    exact o
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    have mono : ∀ t k b, lost s t k b → lost _ t k b := fun t k b =>
      lost_frame (s := s) (s' := { s with
          role := fun m => if m = n0 then .leader else s.role m
          led := fun t => if t = s.term n0 then n0 else s.led t
          size := fun t => if t = s.term n0 then s.len n0 else s.size t
          entry := fun t i => if t = s.term n0 then s.log n0 i else s.entry t i })
        free (fun u x => if_neg x) (fun u x => if_neg x) (fun u x i => if_neg x)
    intro v t k h own'
    have o := a1 v t k h
    have x : t ≠ s.term n0 := by intro x; rw [x] at o; exact o.1 free
    simp only [x, ite_false] at own'
    exact (a2 v t k h own').imp id (mono _ _ _)
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    have mono : ∀ t k b, lost s t k b → lost _ t k b := fun t k b =>
      lost_frame (s := s) (s' := { s with
          role := fun m => if m = n0 then .leader else s.role m
          led := fun t => if t = s.term n0 then n0 else s.led t
          size := fun t => if t = s.term n0 then s.len n0 else s.size t
          entry := fun t i => if t = s.term n0 then s.log n0 i else s.entry t i })
        free (fun u x => if_neg x) (fun u x => if_neg x) (fun u x i => if_neg x)
    intro v c u t k h led ack lt own'
    have o := a1 v t k ack
    have x : t ≠ s.term n0 := by intro x; rw [x] at o; exact o.1 free
    simp only [x, ite_false] at own'
    have y : s.led u = 0 := by
      dsimp only at led
      split at led
      · rename_i z; rw [z]; exact free
      · exact led
    exact (a3 v c u t k h y ack lt own').imp id (mono _ _ _)
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    have mono : ∀ t k b, lost s t k b → lost _ t k b := fun t k b =>
      lost_frame (s := s) (s' := { s with
          role := fun m => if m = n0 then .leader else s.role m
          led := fun t => if t = s.term n0 then n0 else s.led t
          size := fun t => if t = s.term n0 then s.len n0 else s.size t
          entry := fun t i => if t = s.term n0 then s.log n0 i else s.entry t i })
        free (fun u x => if_neg x) (fun u x => if_neg x) (fun u x i => if_neg x)
    intro u led
    by_cases z : u = s.term n0
    · subst z
      refine ⟨q0, quo, fun v vq =>
        ⟨(v1 v n0 _ (List.all_eq_true.mp all v vq)).2.1, fun t k ack lt own' => ?_⟩⟩
      have x : t ≠ s.term n0 := by omega
      simp only [x, ite_false] at own'
      have := a3 v n0 _ t k (List.all_eq_true.mp all v vq) free ack lt own'
      simpa only [ite_true, newer] using this.imp id (mono _ _ _)
    · simp only [z, ite_false] at led
      obtain ⟨q, mq, h⟩ := a4 u led
      refine ⟨q, mq, fun v vq => ⟨(h v vq).1, fun t k ack lt own' => ?_⟩⟩
      have o := a1 v t k ack
      have x : t ≠ s.term n0 := by intro x; rw [x] at o; exact o.1 free
      simp only [x, ite_false] at own'
      have := ((h v vq).2 t k ack lt own').imp id (mono _ _ _)
      simpa only [z, ite_false, newer] using this
  · clear good v2 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    intro t k h
    have o := a6 t k h
    have x : t ≠ s.term n0 := by intro x; rw [x] at o; exact o.1 free
    dsimp only
    simp only [x, ite_false]
    exact o
  · obtain ⟨cand, quo, all⟩ := guard
    have free := open_term good.votes cand quo all
    have own := v5 n0 cand
    subst e
    intro v k ack
    have led := (a1 v _ k ack).1
    have x : s.term v ≠ s.term n0 := by intro x; rw [x] at led; exact led free
    dsimp only
    simp only [x, ite_false]
    exact a7 v k ack

theorem lead_commits (s s' : State) (h0 : Good s) (n0 : Nat) (q0 : List Nat)
    (e : s' = step s (.lead n0 q0)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  obtain ⟨cand, quo, all⟩ := guard
  have free := open_term good.votes cand quo all
  have own := v5 n0 cand
  subst e
  intro n
  have z : (0 : Nat) ≠ s.term n0 := by omega
  dsimp only
  simp only [z, ite_false]
  refine (cs n).imp id ?_
  rintro ⟨t, k, c, rest⟩
  have led := (a6 t k c).1
  have x : t ≠ s.term n0 := by intro x; rw [x] at led; exact led free
  refine ⟨t, k, c, ?_⟩
  simp only [x, ite_false]
  exact rest

theorem lead_good (s s' : State) (g : Good s) (n0 : Nat) (q0 : List Nat)
    (e : s' = step s (.lead n0 q0)) : Good s' :=
  ⟨lead_votes s s' g n0 q0 e,
    lead_logs s s' g n0 q0 e,
    lead_acks s s' g n0 q0 e,
    lead_commits s s' g n0 q0 e⟩

theorem propose_votes (s s' : State) (h0 : Good s) (n0 : Nat)
    (e : s' = step s (.propose n0)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact v1
  · subst e; exact v2
  · subst e; exact v3
  · subst e; exact v4
  · clear good v1 v2 v3 v4 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v6
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem propose_logs (s s' : State) (h0 : Good s) (n0 : Nat)
    (e : s' = step s (.propose n0)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have nz := led_later good.votes guard
    have me := v4 n0 guard
    have ledT : s.led (s.term n0) ≠ 0 := by rw [me.2]; exact me.1
    obtain ⟨len, same⟩ := l4 n0 guard
    subst e
    intro t i
    dsimp only
    by_cases x : t = s.term n0 ∧ i = s.len n0 + 1
    · obtain ⟨rfl, rfl⟩ := x
      simp [ledT]
    · simp only [x, ite_false]
      intro led le
      have le : i ≤ s.size t := by grind
      obtain ⟨a, b, c, d⟩ := l1 t i led le
      refine ⟨a, b, ?_, ?_⟩
      · grind
      · intro j ji
        have := d j ji
        have y : ¬ (t = s.term n0 ∧ j = s.len n0 + 1) := by grind
        have z : ¬ (s.entry t i = s.term n0 ∧ j = s.len n0 + 1) := by
          intro z; rw [z.1, ← len] at c; omega
        simp only [y, z, ite_false]
        exact this
  · have nz := led_later good.votes guard
    have me := v4 n0 guard
    have ledT : s.led (s.term n0) ≠ 0 := by rw [me.2]; exact me.1
    obtain ⟨len, same⟩ := l4 n0 guard
    subst e
    intro t i j led ji
    dsimp only at led ⊢
    intro le
    have o := l2 t i j led ji
    have m := l1 t j led
    grind
  · have nz := led_later good.votes guard
    have me := v4 n0 guard
    have ledT : s.led (s.term n0) ≠ 0 := by rw [me.2]; exact me.1
    obtain ⟨len, same⟩ := l4 n0 guard
    subst e
    intro n i
    dsimp only
    by_cases x : n = n0 ∧ i = s.len n0 + 1
    · obtain ⟨rfl, rfl⟩ := x
      simp only [and_self, ite_true]
      refine fun _ => ⟨Nat.le_refl _, Or.inr ledT, Nat.le_refl _, fun j ji => ?_⟩
      by_cases y : j = s.len n + 1
      · simp [y]
      · simp only [y, and_false, ite_false]
        exact same j (by omega)
    · simp only [x, ite_false]
      intro le
      have le : i ≤ s.len n := by
        split at le
        · rename_i z; rw [z] at x ⊢; omega
        · exact le
      obtain ⟨a, b, c, d⟩ := l3 n i le
      refine ⟨a, b, ?_, fun j ji => ?_⟩
      · split
        · rename_i z; rw [z, ← len] at c; omega
        · exact c
      · have y : ¬ (n = n0 ∧ j = s.len n0 + 1) := by
          rintro ⟨y, z⟩; rw [y] at le; omega
        have z : ¬ (s.log n i = s.term n0 ∧ j = s.len n0 + 1) := by
          rintro ⟨y, z⟩; rw [y, ← len] at c; omega
        simp only [y, z, ite_false]
        exact d j ji
  · clear good v1 v2 v3 v5 v6 l1 l2 l3 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · have nz := led_later good.votes guard
    have me := v4 n0 guard
    have ledT : s.led (s.term n0) ≠ 0 := by rw [me.2]; exact me.1
    obtain ⟨len, same⟩ := l4 n0 guard
    subst e
    obtain ⟨b1, b2, b3, b4, b5⟩ := l5
    have z : (0 : Nat) ≠ s.term n0 := Ne.symm nz
    have b := b2 n0
    dsimp only
    simp only [z, ite_false, false_and]
    refine ⟨b1, fun n => ?_, fun t led => ?_, fun n i le => ?_, fun t i le => ?_⟩
    · have := b2 n; split <;> omega
    · have := b3 t led; split <;> omega
    · have := b4 n i le; grind
    · have := b5 t i le; grind

theorem propose_acks (s s' : State) (h0 : Good s) (n0 : Nat)
    (e : s' = step s (.propose n0)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear good v1 v2 v3 v5 v6 v7 l2 l3 l5 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · have nz := led_later good.votes guard
    have me := v4 n0 guard
    have ledT : s.led (s.term n0) ≠ 0 := by rw [me.2]; exact me.1
    obtain ⟨len, same⟩ := l4 n0 guard
    subst e
    have mono : ∀ t k b, lost s t k b → lost _ t k b := fun t k b h =>
      lost_keeps (s := s) (s' := { s with
          len := fun m => if m = n0 then s.len n0 + 1 else s.len m
          log := fun m i => if m = n0 ∧ i = s.len n0 + 1 then s.term n0 else s.log m i
          size := fun t => if t = s.term n0 then s.len n0 + 1 else s.size t
          entry := fun t i =>
            if t = s.term n0 ∧ i = s.len n0 + 1 then s.term n0 else s.entry t i })
        (fun u l => l) (fun u tu l no y => no (by
          obtain ⟨y, z⟩ := y
          dsimp only at y z
          unfold has
          grind)) h
    have old : ∀ v t k, s.acked v t k = true → ¬ (t = s.term n0 ∧ k = s.len n0 + 1) := by
      intro v t k ack x
      have o := a1 v t k ack
      rw [x.1, x.2, ← len] at o
      omega
    intro v t k ack own'
    simp only [old v t k ack, ite_false] at own'
    refine (a2 v t k ack own').imp (fun h => ?_) (mono _ _ _)
    dsimp only
    grind
  · have nz := led_later good.votes guard
    have me := v4 n0 guard
    have ledT : s.led (s.term n0) ≠ 0 := by rw [me.2]; exact me.1
    obtain ⟨len, same⟩ := l4 n0 guard
    subst e
    have mono : ∀ t k b, lost s t k b → lost _ t k b := fun t k b h =>
      lost_keeps (s := s) (s' := { s with
          len := fun m => if m = n0 then s.len n0 + 1 else s.len m
          log := fun m i => if m = n0 ∧ i = s.len n0 + 1 then s.term n0 else s.log m i
          size := fun t => if t = s.term n0 then s.len n0 + 1 else s.size t
          entry := fun t i =>
            if t = s.term n0 ∧ i = s.len n0 + 1 then s.term n0 else s.entry t i })
        (fun u l => l) (fun u tu l no y => no (by
          obtain ⟨y, z⟩ := y
          dsimp only at y z
          unfold has
          grind)) h
    have old : ∀ v t k, s.acked v t k = true → ¬ (t = s.term n0 ∧ k = s.len n0 + 1) := by
      intro v t k ack x
      have o := a1 v t k ack
      rw [x.1, x.2, ← len] at o
      omega
    intro v c u t k h led ack lt own'
    simp only [old v t k ack, ite_false] at own'
    exact (a3 v c u t k h led ack lt own').imp id (mono _ _ _)
  · have nz := led_later good.votes guard
    have me := v4 n0 guard
    have ledT : s.led (s.term n0) ≠ 0 := by rw [me.2]; exact me.1
    obtain ⟨len, same⟩ := l4 n0 guard
    subst e
    have mono : ∀ t k b, lost s t k b → lost _ t k b := fun t k b h =>
      lost_keeps (s := s) (s' := { s with
          len := fun m => if m = n0 then s.len n0 + 1 else s.len m
          log := fun m i => if m = n0 ∧ i = s.len n0 + 1 then s.term n0 else s.log m i
          size := fun t => if t = s.term n0 then s.len n0 + 1 else s.size t
          entry := fun t i =>
            if t = s.term n0 ∧ i = s.len n0 + 1 then s.term n0 else s.entry t i })
        (fun u l => l) (fun u tu l no y => no (by
          obtain ⟨y, z⟩ := y
          dsimp only at y z
          unfold has
          grind)) h
    have old : ∀ v t k, s.acked v t k = true → ¬ (t = s.term n0 ∧ k = s.len n0 + 1) := by
      intro v t k ack x
      have o := a1 v t k ack
      rw [x.1, x.2, ← len] at o
      omega
    intro u led
    obtain ⟨q, mq, h⟩ := a4 u led
    refine ⟨q, mq, fun v vq => ⟨(h v vq).1, fun t k ack lt own' => ?_⟩⟩
    simp only [old v t k ack, ite_false] at own'
    exact ((h v vq).2 t k ack lt own').imp id (mono _ _ _)
  · clear good v1 v2 v3 v5 v6 v7 l1 l2 l5 a1 a2 a3 a4 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · clear good v1 v2 v5 v6 v7 l1 l2 l3 l5 a2 a3 a4 a5 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem propose_commits (s s' : State) (h0 : Good s) (n0 : Nat)
    (e : s' = step s (.propose n0)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  have nz := led_later good.votes guard
  have me := v4 n0 guard
  have ledT : s.led (s.term n0) ≠ 0 := by rw [me.2]; exact me.1
  obtain ⟨len, same⟩ := l4 n0 guard
  subst e
  intro n
  have z : (0 : Nat) ≠ s.term n0 := Ne.symm nz
  dsimp only
  simp only [z, ite_false]
  refine (cs n).imp id ?_
  rintro ⟨t, k, c, ck, tn, kl, e⟩
  obtain ⟨_, _, q, mq, all⟩ := a6 t k c
  obtain ⟨w, wq, _⟩ := meet mq mq
  have ks := (a1 w t k (all w wq)).2.1
  have x : ¬ (t = s.term n0 ∧ s.commit n = s.len n0 + 1) := by
    rintro ⟨x, y⟩; rw [x, ← len] at ks; omega
  have y : ¬ (n = n0 ∧ s.commit n = s.len n0 + 1) := by
    rintro ⟨x, y⟩; rw [x] at kl y; omega
  refine ⟨t, k, c, ck, tn, ?_, ?_⟩
  · split
    · rename_i z; rw [z] at kl ⊢; omega
    · exact kl
  simp only [x, y, ite_false]
  exact e

theorem propose_good (s s' : State) (g : Good s) (n0 : Nat)
    (e : s' = step s (.propose n0)) : Good s' :=
  ⟨propose_votes s s' g n0 e,
    propose_logs s s' g n0 e,
    propose_acks s s' g n0 e,
    propose_commits s s' g n0 e⟩

theorem accept_votes (s s' : State) (h0 : Good s) (n0 t0 p0 u0 : Nat)
    (e : s' = step s (.accept n0 t0 p0 u0)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact v1
  · subst e; exact v2
  · subst e; exact v3
  · subst e; exact v4
  · clear good v1 v2 v3 v4 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact v6
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem accept_logs (s s' : State) (h0 : Good s) (n0 t0 p0 u0 : Nat)
    (e : s' = step s (.accept n0 t0 p0 u0)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact l1
  · subst e; exact l2
  · obtain ⟨role, ledT, term, pu, us, pl, meets⟩ := guard
    have low : ∀ i, i ≤ p0 → s.log n0 i = s.entry t0 i := by
      intro i le
      rw [(l3 n0 p0 pl).2.2.2 i le, (l1 t0 p0 ledT (by omega)).2.2.2 i le, meets]
    have part : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
        ∀ i, i ≤ k → s.log n0 i = s.entry t0 i := by
      intro k t kl e1 ks e2 i le
      rw [(l3 n0 k kl).2.2.2 i le, (l1 t0 k ledT ks).2.2.2 i le, e1, e2]
    have yes : agrees s n0 t0 p0 u0 = true → ∀ i, p0 < i → i ≤ u0 → i ≤ s.len n0 →
        s.log n0 i = s.entry t0 i := by
      intro h i a b c
      have := List.all_eq_true.mp h (i - p0 - 1) (List.mem_range.mpr (by omega))
      rw [show p0 + (i - p0 - 1) + 1 = i by omega] at this
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      omega
    have no : agrees s n0 t0 p0 u0 = false → ∃ i, p0 < i ∧ i ≤ u0 ∧ i ≤ s.len n0 ∧
        s.log n0 i ≠ s.entry t0 i := by
      intro h
      obtain ⟨d, md, hd⟩ := List.all_eq_false.mp h
      have := List.mem_range.mp md
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hd
      exact ⟨p0 + d + 1, by omega, by omega, by omega, hd.2⟩
    subst e
    intro n i
    dsimp only
    by_cases x : n = n0
    · subst x
      simp only [ite_true, true_and]
      intro le
      by_cases y : i ≤ u0
      · have low' : ∀ j, j ≤ i →
            (if p0 < j ∧ j ≤ u0 then s.entry t0 j else s.log n j) = s.entry t0 j := by
          intro j ji
          split
          · rfl
          · exact low j (by omega)
        rw [low' i (Nat.le_refl i)]
        obtain ⟨a, b, c, d⟩ := l1 t0 i ledT (by omega)
        exact ⟨by omega, b, c, fun j ji => by rw [low' j ji]; exact d j ji⟩
      · have h : agrees s n t0 p0 u0 = true := by
          apply Classical.byContradiction
          intro h
          simp only [h, Bool.false_eq_true, ite_false] at le
          omega
        simp only [h, ite_true] at le
        have il : i ≤ s.len n := by omega
        have keep : ∀ j, j ≤ i →
            (if p0 < j ∧ j ≤ u0 then s.entry t0 j else s.log n j) = s.log n j := by
          intro j ji
          split
          · rename_i z; exact (yes h j z.1 z.2 (by omega)).symm
          · rfl
        rw [keep i (Nat.le_refl i)]
        obtain ⟨a, b, c, d⟩ := l3 n i il
        exact ⟨a, b, c, fun j ji => by rw [keep j ji]; exact d j ji⟩
    · simp only [x, ite_false, false_and]
      exact l3 n i
  · obtain ⟨role, ledT, term, pu, us, pl, meets⟩ := guard
    have low : ∀ i, i ≤ p0 → s.log n0 i = s.entry t0 i := by
      intro i le
      rw [(l3 n0 p0 pl).2.2.2 i le, (l1 t0 p0 ledT (by omega)).2.2.2 i le, meets]
    have part : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
        ∀ i, i ≤ k → s.log n0 i = s.entry t0 i := by
      intro k t kl e1 ks e2 i le
      rw [(l3 n0 k kl).2.2.2 i le, (l1 t0 k ledT ks).2.2.2 i le, e1, e2]
    have yes : agrees s n0 t0 p0 u0 = true → ∀ i, p0 < i → i ≤ u0 → i ≤ s.len n0 →
        s.log n0 i = s.entry t0 i := by
      intro h i a b c
      have := List.all_eq_true.mp h (i - p0 - 1) (List.mem_range.mpr (by omega))
      rw [show p0 + (i - p0 - 1) + 1 = i by omega] at this
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      omega
    have no : agrees s n0 t0 p0 u0 = false → ∃ i, p0 < i ∧ i ≤ u0 ∧ i ≤ s.len n0 ∧
        s.log n0 i ≠ s.entry t0 i := by
      intro h
      obtain ⟨d, md, hd⟩ := List.all_eq_false.mp h
      have := List.mem_range.mp md
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hd
      exact ⟨p0 + d + 1, by omega, by omega, by omega, hd.2⟩
    subst e
    intro n r
    dsimp only at r ⊢
    obtain ⟨e1, e2⟩ := l4 n r
    by_cases x : n = n0
    · subst x
      rw [term] at e1 e2 ⊢
      have h : agrees s n t0 p0 u0 = true := by
        apply Classical.byContradiction
        intro h
        obtain ⟨i, a, b, c, d⟩ := no (by simpa using h)
        exact d (e2 i c)
      simp only [h, ite_true]
      refine ⟨by omega, fun i le => ?_⟩
      split
      · rfl
      · exact e2 i (by omega)
    · simp only [x, ite_false, false_and]
      exact ⟨e1, e2⟩
  · obtain ⟨role, ledT, term, pu, us, pl, meets⟩ := guard
    have low : ∀ i, i ≤ p0 → s.log n0 i = s.entry t0 i := by
      intro i le
      rw [(l3 n0 p0 pl).2.2.2 i le, (l1 t0 p0 ledT (by omega)).2.2.2 i le, meets]
    have part : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
        ∀ i, i ≤ k → s.log n0 i = s.entry t0 i := by
      intro k t kl e1 ks e2 i le
      rw [(l3 n0 k kl).2.2.2 i le, (l1 t0 k ledT ks).2.2.2 i le, e1, e2]
    have yes : agrees s n0 t0 p0 u0 = true → ∀ i, p0 < i → i ≤ u0 → i ≤ s.len n0 →
        s.log n0 i = s.entry t0 i := by
      intro h i a b c
      have := List.all_eq_true.mp h (i - p0 - 1) (List.mem_range.mpr (by omega))
      rw [show p0 + (i - p0 - 1) + 1 = i by omega] at this
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      omega
    have no : agrees s n0 t0 p0 u0 = false → ∃ i, p0 < i ∧ i ≤ u0 ∧ i ≤ s.len n0 ∧
        s.log n0 i ≠ s.entry t0 i := by
      intro h
      obtain ⟨d, md, hd⟩ := List.all_eq_false.mp h
      have := List.mem_range.mp md
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hd
      exact ⟨p0 + d + 1, by omega, by omega, by omega, hd.2⟩
    subst e
    obtain ⟨b1, b2, b3, b4, b5⟩ := l5
    dsimp only
    refine ⟨b1, fun n => ?_, b3, fun n i le => ?_, b5⟩
    · have b := b2 n
      split
      · rename_i x
        subst x
        split
        · omega
        · rename_i h
          obtain ⟨i, a, b, c, d⟩ := no (by simpa using h)
          apply Classical.byContradiction
          intro y
          exact d (by rw [b4 n i (by omega), b5 t0 i (by omega)])
      · exact b
    · split
      · exact b5 t0 i le
      · exact b4 n i le

theorem accept_acks (s s' : State) (h0 : Good s) (n0 t0 p0 u0 : Nat)
    (e : s' = step s (.accept n0 t0 p0 u0)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · obtain ⟨role, ledT, term, pu, us, pl, meets⟩ := guard
    have low : ∀ i, i ≤ p0 → s.log n0 i = s.entry t0 i := by
      intro i le
      rw [(l3 n0 p0 pl).2.2.2 i le, (l1 t0 p0 ledT (by omega)).2.2.2 i le, meets]
    have part : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
        ∀ i, i ≤ k → s.log n0 i = s.entry t0 i := by
      intro k t kl e1 ks e2 i le
      rw [(l3 n0 k kl).2.2.2 i le, (l1 t0 k ledT ks).2.2.2 i le, e1, e2]
    have yes : agrees s n0 t0 p0 u0 = true → ∀ i, p0 < i → i ≤ u0 → i ≤ s.len n0 →
        s.log n0 i = s.entry t0 i := by
      intro h i a b c
      have := List.all_eq_true.mp h (i - p0 - 1) (List.mem_range.mpr (by omega))
      rw [show p0 + (i - p0 - 1) + 1 = i by omega] at this
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      omega
    have no : agrees s n0 t0 p0 u0 = false → ∃ i, p0 < i ∧ i ≤ u0 ∧ i ≤ s.len n0 ∧
        s.log n0 i ≠ s.entry t0 i := by
      intro h
      obtain ⟨d, md, hd⟩ := List.all_eq_false.mp h
      have := List.mem_range.mp md
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hd
      exact ⟨p0 + d + 1, by omega, by omega, by omega, hd.2⟩
    subst e
    have stay : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
        k ≤ (if agrees s n0 t0 p0 u0 = true then max (s.len n0) u0 else u0) ∧
        (if p0 < k ∧ k ≤ u0 then s.entry t0 k else s.log n0 k) = t := by
      intro k t kl e1 ks e2
      refine ⟨?_, by split <;> assumption⟩
      split
      · omega
      · rename_i h
        obtain ⟨i, a, b, c, d⟩ := no (by simpa using h)
        apply Classical.byContradiction
        intro y
        exact d (part k t kl e1 ks e2 i (by omega))
    intro v t k ack own'
    dsimp only at ack own' ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ack
    by_cases x : v = n0
    · subst x
      simp only [ite_true, true_and]
      by_cases has' : k ≤ s.size t0 ∧ s.entry t0 k = t
      · rcases ack with ⟨_, rfl, ku⟩ | ack
        · left
          refine ⟨by split <;> omega, ?_⟩
          split
          · exact own'
          · rw [low k (by omega)]; exact own'
        · rcases a2 v t k ack own' with h | ⟨u, tu, ub, l, n⟩
          · exact Or.inl (stay k t h.1 h.2 has'.1 has'.2)
          · exact Or.inr ⟨u, tu, ub, l, n⟩
      · right
        have ne : t ≠ t0 := by
          intro z
          subst z
          rcases ack with ⟨_, _, ku⟩ | ack
          · exact has' ⟨by omega, own'⟩
          · exact has' ⟨(a1 v t k ack).2.1, own'⟩
        have le : t ≤ t0 := by
          rcases ack with ⟨_, h, _⟩ | ack
          · omega
          · have := (a1 v t k ack).2.2; omega
        exact ⟨t0, by omega, by simp only [term]; omega, ledT, has'⟩
    · simp only [x, ite_false, false_and]
      have ack : s.acked v t k = true := by simpa [x] using ack
      exact a2 v t k ack own'
  · clear good v2 v6 v7 l1 l2 l3 l4 l5 a1 a2 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · obtain ⟨role, ledT, term, pu, us, pl, meets⟩ := guard
    have low : ∀ i, i ≤ p0 → s.log n0 i = s.entry t0 i := by
      intro i le
      rw [(l3 n0 p0 pl).2.2.2 i le, (l1 t0 p0 ledT (by omega)).2.2.2 i le, meets]
    have part : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
        ∀ i, i ≤ k → s.log n0 i = s.entry t0 i := by
      intro k t kl e1 ks e2 i le
      rw [(l3 n0 k kl).2.2.2 i le, (l1 t0 k ledT ks).2.2.2 i le, e1, e2]
    have yes : agrees s n0 t0 p0 u0 = true → ∀ i, p0 < i → i ≤ u0 → i ≤ s.len n0 →
        s.log n0 i = s.entry t0 i := by
      intro h i a b c
      have := List.all_eq_true.mp h (i - p0 - 1) (List.mem_range.mpr (by omega))
      rw [show p0 + (i - p0 - 1) + 1 = i by omega] at this
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      omega
    have no : agrees s n0 t0 p0 u0 = false → ∃ i, p0 < i ∧ i ≤ u0 ∧ i ≤ s.len n0 ∧
        s.log n0 i ≠ s.entry t0 i := by
      intro h
      obtain ⟨d, md, hd⟩ := List.all_eq_false.mp h
      have := List.mem_range.mp md
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hd
      exact ⟨p0 + d + 1, by omega, by omega, by omega, hd.2⟩
    subst e
    intro u led
    obtain ⟨q, mq, h⟩ := a4 u led
    refine ⟨q, mq, fun v vq => ⟨(h v vq).1, fun t k ack lt own' => ?_⟩⟩
    dsimp only at ack
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ack
    rcases ack with ⟨rfl, rfl, _⟩ | ack
    · have := (h v vq).1
      omega
    · exact (h v vq).2 t k ack lt own'
  · subst e; exact a5
  · clear good v1 v2 v3 v4 v5 v6 v7 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · obtain ⟨role, ledT, term, pu, us, pl, meets⟩ := guard
    have low : ∀ i, i ≤ p0 → s.log n0 i = s.entry t0 i := by
      intro i le
      rw [(l3 n0 p0 pl).2.2.2 i le, (l1 t0 p0 ledT (by omega)).2.2.2 i le, meets]
    have part : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
        ∀ i, i ≤ k → s.log n0 i = s.entry t0 i := by
      intro k t kl e1 ks e2 i le
      rw [(l3 n0 k kl).2.2.2 i le, (l1 t0 k ledT ks).2.2.2 i le, e1, e2]
    have yes : agrees s n0 t0 p0 u0 = true → ∀ i, p0 < i → i ≤ u0 → i ≤ s.len n0 →
        s.log n0 i = s.entry t0 i := by
      intro h i a b c
      have := List.all_eq_true.mp h (i - p0 - 1) (List.mem_range.mpr (by omega))
      rw [show p0 + (i - p0 - 1) + 1 = i by omega] at this
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      omega
    have no : agrees s n0 t0 p0 u0 = false → ∃ i, p0 < i ∧ i ≤ u0 ∧ i ≤ s.len n0 ∧
        s.log n0 i ≠ s.entry t0 i := by
      intro h
      obtain ⟨d, md, hd⟩ := List.all_eq_false.mp h
      have := List.mem_range.mp md
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hd
      exact ⟨p0 + d + 1, by omega, by omega, by omega, hd.2⟩
    subst e
    have stay : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
        k ≤ (if agrees s n0 t0 p0 u0 = true then max (s.len n0) u0 else u0) ∧
        (if p0 < k ∧ k ≤ u0 then s.entry t0 k else s.log n0 k) = t := by
      intro k t kl e1 ks e2
      refine ⟨?_, by split <;> assumption⟩
      split
      · omega
      · rename_i h
        obtain ⟨i, a, b, c, d⟩ := no (by simpa using h)
        apply Classical.byContradiction
        intro y
        exact d (part k t kl e1 ks e2 i (by omega))
    intro v k ack
    dsimp only at ack ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ack
    by_cases x : v = n0
    · subst x
      simp only [ite_true, true_and]
      rw [term] at ack ⊢
      rcases ack with ⟨_, _, ku⟩ | ack
      · refine ⟨by split <;> omega, ?_⟩
        split
        · rfl
        · exact low k (by omega)
      · rw [← term] at ack
        have h := a7 v k ack
        rw [term] at h ack
        exact stay k _ h.1 h.2 (a1 v t0 k ack).2.1 rfl
    · simp only [x, ite_false, false_and]
      exact a7 v k (by simpa [x] using ack)

theorem accept_commits (s s' : State) (h0 : Good s) (n0 t0 p0 u0 : Nat)
    (e : s' = step s (.accept n0 t0 p0 u0)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  obtain ⟨role, ledT, term, pu, us, pl, meets⟩ := guard
  have low : ∀ i, i ≤ p0 → s.log n0 i = s.entry t0 i := by
    intro i le
    rw [(l3 n0 p0 pl).2.2.2 i le, (l1 t0 p0 ledT (by omega)).2.2.2 i le, meets]
  have part : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
      ∀ i, i ≤ k → s.log n0 i = s.entry t0 i := by
    intro k t kl e1 ks e2 i le
    rw [(l3 n0 k kl).2.2.2 i le, (l1 t0 k ledT ks).2.2.2 i le, e1, e2]
  have yes : agrees s n0 t0 p0 u0 = true → ∀ i, p0 < i → i ≤ u0 → i ≤ s.len n0 →
      s.log n0 i = s.entry t0 i := by
    intro h i a b c
    have := List.all_eq_true.mp h (i - p0 - 1) (List.mem_range.mpr (by omega))
    rw [show p0 + (i - p0 - 1) + 1 = i by omega] at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    omega
  have no : agrees s n0 t0 p0 u0 = false → ∃ i, p0 < i ∧ i ≤ u0 ∧ i ≤ s.len n0 ∧
      s.log n0 i ≠ s.entry t0 i := by
    intro h
    obtain ⟨d, md, hd⟩ := List.all_eq_false.mp h
    have := List.mem_range.mp md
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hd
    exact ⟨p0 + d + 1, by omega, by omega, by omega, hd.2⟩
  subst e
  have stay : ∀ k t, k ≤ s.len n0 → s.log n0 k = t → k ≤ s.size t0 → s.entry t0 k = t →
      k ≤ (if agrees s n0 t0 p0 u0 = true then max (s.len n0) u0 else u0) ∧
      (if p0 < k ∧ k ≤ u0 then s.entry t0 k else s.log n0 k) = t := by
    intro k t kl e1 ks e2
    refine ⟨?_, by split <;> assumption⟩
    split
    · omega
    · rename_i h
      obtain ⟨i, a, b, c, d⟩ := no (by simpa using h)
      apply Classical.byContradiction
      intro y
      exact d (part k t kl e1 ks e2 i (by omega))
  intro n
  dsimp only
  rcases cs n with h | ⟨t, k, c, ck, tn, kl, e⟩
  · exact Or.inl h
  · refine Or.inr ⟨t, k, c, ck, tn, ?_⟩
    by_cases x : n = n0
    · subst x
      simp only [ite_true, true_and]
      have h := complete good.votes good.logs good.acks c t0 (by omega) ledT
      have eq : s.entry t0 (s.commit n) = s.entry t (s.commit n) := by
        rw [(l1 t0 k ledT h.1).2.2.2 _ ck, h.2]
      exact stay _ _ kl e (Nat.le_trans ck h.1) eq
    · simp only [x, ite_false, false_and]
      exact ⟨kl, e⟩

theorem accept_good (s s' : State) (g : Good s) (n0 t0 p0 u0 : Nat)
    (e : s' = step s (.accept n0 t0 p0 u0)) : Good s' :=
  ⟨accept_votes s s' g n0 t0 p0 u0 e,
    accept_logs s s' g n0 t0 p0 u0 e,
    accept_acks s s' g n0 t0 p0 u0 e,
    accept_commits s s' g n0 t0 p0 u0 e⟩

theorem decide_votes (s s' : State) (h0 : Good s) (n0 u0 : Nat) (q0 : List Nat)
    (e : s' = step s (.decide n0 u0 q0)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact v1
  · subst e; exact v2
  · subst e; exact v3
  · subst e; exact v4
  · subst e; exact v5
  · subst e; exact v6
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem decide_logs (s s' : State) (h0 : Good s) (n0 u0 : Nat) (q0 : List Nat)
    (e : s' = step s (.decide n0 u0 q0)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact l1
  · subst e; exact l2
  · subst e; exact l3
  · subst e; exact l4
  · subst e; exact l5

theorem decide_acks (s s' : State) (h0 : Good s) (n0 u0 : Nat) (q0 : List Nat)
    (e : s' = step s (.decide n0 u0 q0)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact a1
  · subst e; exact a2
  · subst e; exact a3
  · subst e; exact a4
  · subst e; exact a5
  · clear good v1 v2 v3 v5 v6 v7 l2 l3 l5 a1 a2 a3 a4 a5 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)
  · subst e; exact a7

theorem decide_commits (s s' : State) (h0 : Good s) (n0 u0 : Nat) (q0 : List Nat)
    (e : s' = step s (.decide n0 u0 q0)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  obtain ⟨r, le, ul, own, mq, all⟩ := guard
  subst e
  intro n
  dsimp only
  by_cases x : n = n0
  · subst x
    refine Or.inr ⟨s.term n, u0, by simp, by simp, Nat.le_refl _, by simpa using ul, ?_⟩
    simpa using (l4 n r).2 u0 ul
  · simp only [x, ite_false]
    rcases cs n with h | ⟨t, k, c, rest⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, k, by simp [c], rest⟩

theorem decide_good (s s' : State) (g : Good s) (n0 u0 : Nat) (q0 : List Nat)
    (e : s' = step s (.decide n0 u0 q0)) : Good s' :=
  ⟨decide_votes s s' g n0 u0 q0 e,
    decide_logs s s' g n0 u0 q0 e,
    decide_acks s s' g n0 u0 q0 e,
    decide_commits s s' g n0 u0 q0 e⟩

theorem learn_votes (s s' : State) (h0 : Good s) (n0 u0 t0 k0 : Nat)
    (e : s' = step s (.learn n0 u0 t0 k0)) : Votes s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.votes
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact v1
  · subst e; exact v2
  · subst e; exact v3
  · subst e; exact v4
  · subst e; exact v5
  · subst e; exact v6
  · clear good v1 v2 v3 v4 v5 v6 l1 l2 l3 l4 l5 a1 a2 a3 a4 a5 a6 a7 cs
    subst e
    try simp only [Quorum, has, lost, newer, last, Commits] at *
    grind (branches := 14) (instances := 4000)

theorem learn_logs (s s' : State) (h0 : Good s) (n0 u0 t0 k0 : Nat)
    (e : s' = step s (.learn n0 u0 t0 k0)) : Logs s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.logs
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact l1
  · subst e; exact l2
  · subst e; exact l3
  · subst e; exact l4
  · subst e; exact l5

theorem learn_acks (s s' : State) (h0 : Good s) (n0 u0 t0 k0 : Nat)
    (e : s' = step s (.learn n0 u0 t0 k0)) : Acks s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.acks
  rename_i guard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst e; exact a1
  · subst e; exact a2
  · subst e; exact a3
  · subst e; exact a4
  · subst e; exact a5
  · subst e; exact a6
  · subst e; exact a7

theorem learn_commits (s s' : State) (h0 : Good s) (n0 u0 t0 k0 : Nat)
    (e : s' = step s (.learn n0 u0 t0 k0)) : Commits s' := by
  have good := h0
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7⟩, ⟨l1, l2, l3, l4, l5⟩, ⟨a1, a2, a3, a4, a5, a6, a7⟩, cs⟩ :=
    h0
  simp only [step] at e
  split at e
  case isFalse => subst e; exact good.commits
  rename_i guard
  obtain ⟨le, uk, tt, c, ack⟩ := guard
  subst e
  intro n
  dsimp only
  by_cases x : n = n0
  · subst x
    have h := a7 n u0 ack
    have led := (a1 n _ u0 ack).1
    have old := complete good.votes good.logs good.acks c _ tt led
    refine Or.inr ⟨t0, k0, c, by simpa using uk, tt, by simpa using h.1, ?_⟩
    simp only [ite_true]
    rw [h.2, (l1 _ k0 led old.1).2.2.2 u0 uk, old.2]
  · simp only [x, ite_false]
    exact cs n

theorem learn_good (s s' : State) (g : Good s) (n0 u0 t0 k0 : Nat)
    (e : s' = step s (.learn n0 u0 t0 k0)) : Good s' :=
  ⟨learn_votes s s' g n0 u0 t0 k0 e,
    learn_logs s s' g n0 u0 t0 k0 e,
    learn_acks s s' g n0 u0 t0 k0 e,
    learn_commits s s' g n0 u0 t0 k0 e⟩

theorem step_good (s : State) (g : Good s) (a : Action) : Good (step s a) := by
  cases a with
  | start vs sz => exact start_good s _ g vs sz rfl
  | campaign c0 => exact campaign_good s _ g c0 rfl
  | follow n0 t0 => exact follow_good s _ g n0 t0 rfl
  | grant v0 c0 t0 => exact grant_good s _ g v0 c0 t0 rfl
  | lead n0 q0 => exact lead_good s _ g n0 q0 rfl
  | propose n0 => exact propose_good s _ g n0 rfl
  | accept n0 t0 p0 u0 => exact accept_good s _ g n0 t0 p0 u0 rfl
  | decide n0 u0 q0 => exact decide_good s _ g n0 u0 q0 rfl
  | learn n0 u0 t0 k0 => exact learn_good s _ g n0 u0 t0 k0 rfl

theorem init_good : Good init := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [init, Commits]

theorem reached_good (actions : List Action) : ∀ s, Good s → Good (actions.foldl step s) := by
  induction actions with
  | nil => exact fun _ g => g
  | cons a _ ih => exact fun s g => ih _ (step_good s g a)

end EtcdRaft

theorem EtcdRaft.safe.always.holds : EtcdRaft.safe.always := by
  intro actions
  have g : EtcdRaft.Good (EtcdRaft.run actions) :=
    EtcdRaft.reached_good actions _ EtcdRaft.init_good
  refine ⟨fun a b la lb same => ?_, fun _ _ => EtcdRaft.agree g⟩
  have x := (g.votes.leader a la).2
  have y := (g.votes.leader b lb).2
  rw [same] at x
  exact x.symm.trans y
