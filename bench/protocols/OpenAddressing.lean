namespace OpenAddressing

abbrev Writer := Nat
abbrev Fingerprint := Int
abbrev Cell := Option Fingerprint

inductive Location where
  | pick
  | put
  | waitEv
  | endWEv
  | chkSnc
  | cntns
  | onSnc
  | insrt
  | isMth
  | cas
  | tryEv
  | waitIns
  | endEv
  | strIns
  | nestedIns
  | set
  | flush
  | rtrn
  | done
  deriving DecidableEq

structure Constants where
  size : Int
  fps : List Fingerprint
  lowest : Fingerprint
  highest : Fingerprint
  writers : Nat
  readers : Nat
  limit : Int

def Constants.valid (c : Constants) : Prop :=
  0 < c.size ∧ 0 ≤ c.limit ∧ 2 * c.limit ≤ c.size ∧ 0 < c.lowest ∧ c.lowest < c.highest ∧
    c.lowest ∈ c.fps ∧ c.highest ∈ c.fps ∧ ∀ f ∈ c.fps, c.lowest ≤ f ∧ f ≤ c.highest

instance (c : Constants) : Decidable c.valid := by unfold Constants.valid; infer_instance

structure Frame where
  ei : Int
  ej : Int
  lo : Cell

structure State where
  started : Bool
  const : Constants
  table : Int → Cell
  external : List Fingerprint
  newexternal : List Fingerprint
  evict : Bool
  waitCnt : Int
  history : Fingerprint → Bool
  pc : Writer → Location
  stack : Writer → List Frame
  ei : Writer → Int
  ej : Writer → Int
  lo : Writer → Cell
  fp : Writer → Fingerprint
  index : Writer → Int
  result : Writer → Bool
  expected : Writer → Cell

inductive Action where
  | start (c : Constants)
  | pick (p : Writer) (f : Fingerprint)
  | finish (p : Writer)
  | put (p : Writer)
  | waitEv (p : Writer)
  | endWEv (p : Writer)
  | chkSnc (p : Writer)
  | cntns (p : Writer)
  | onSnc (p : Writer)
  | insrt (p : Writer)
  | isMth (p : Writer)
  | cas (p : Writer)
  | tryEv (p : Writer)
  | waitIns (p : Writer)
  | endEv (p : Writer)
  | strIns (p : Writer)
  | nestedIns (p : Writer)
  | set (p : Writer)
  | flush (p : Writer)
  | rtrn (p : Writer)

def update {α β : Type} [DecidableEq α] (f : α → β) (i : α) (v : β) : α → β :=
  fun j => if j = i then v else f j

def largest (l : List Fingerprint) : Fingerprint := l.getLast?.getD 0

def smaller (old new : List Fingerprint) (f : Fingerprint) : List Fingerprint :=
  old.filter fun g => decide (g < f ∧ largest new < g)

def larger (old new : List Fingerprint) : List Fingerprint :=
  if new = [] then old else old.filter fun g => decide (largest new < g)

def wrap (i size : Int) : Int := if i % size = 0 then size else i % size

def Constants.idx (c : Constants) (f : Fingerprint) (p : Int) : Int :=
  wrap ((c.size - 1) / (c.highest - c.lowest) * (f - c.lowest + 1) + p) c.size

def Constants.wrapped (c : Constants) (f : Fingerprint) (pos : Int) : Prop :=
  wrap pos c.size < c.idx f 0

instance (c : Constants) (f : Fingerprint) (pos : Int) : Decidable (c.wrapped f pos) := by
  unfold Constants.wrapped; infer_instance

def Constants.compare (c : Constants) (a : Cell) (i : Int) (b : Cell) (j : Int) : Int :=
  match a, b with
  | some f, some g =>
    if f ∈ c.fps ∧ g ∈ c.fps then
      if c.wrapped f i ↔ c.wrapped g j then if j < i ∧ f < g then -1 else 1
      else if i < j ∧ f < g then -1
      else if j < i ∧ g < f then -1
      else 0
    else 0
  | _, _ => 0

def isMatch (f : Fingerprint) (c : Cell) : Prop := c = some f ∨ c = some (-f)

instance (f : Fingerprint) (c : Cell) : Decidable (isMatch f c) := by
  unfold isMatch; infer_instance

def isMarked (c : Cell) : Prop := c.any (· < 0)

instance (c : Cell) : Decidable (isMarked c) := by unfold isMarked; infer_instance

def lower (c : Cell) (i : Int) : Cell := c.map fun j => if j < i then j else i

def begun (c : Constants) : State where
  started := true
  const := c
  table := fun _ => none
  external := []
  newexternal := []
  evict := false
  waitCnt := 0
  history := fun _ => false
  pc := fun _ => .pick
  stack := fun _ => []
  ei := fun _ => 1
  ej := fun _ => 1
  lo := fun _ => some 0
  fp := fun _ => 0
  index := fun _ => 0
  result := fun _ => false
  expected := fun _ => some (-1)

def init : State := { begun ⟨1, [], 0, 0, 0, 0, 0⟩ with started := false }

def goto (s : State) (p : Writer) (l : Location) : State := { s with pc := update s.pc p l }

def probe (s : State) (p : Writer) : Int := s.const.idx (s.fp p) (s.index p)

def place (s : State) (i : Int) : Int := wrap i s.const.size

def last (s : State) : Int := s.const.size + s.const.limit

def flushes (s : State) (p : Writer) (f : Fingerprint) : Prop :=
  largest s.newexternal < f ∧
    ((s.ei p ≤ s.const.size ∧ ¬ s.const.wrapped f (s.ei p)) ∨
      (s.const.size < s.ei p ∧ s.const.wrapped f (s.ei p)))

instance (s : State) (p : Writer) (f : Fingerprint) : Decidable (flushes s p f) := by
  unfold flushes; infer_instance

def flushed (s : State) (p : Writer) : State :=
  let cell := s.table (place s (s.ei p))
  let next := { s with lo := update s.lo p cell, ei := update s.ei p (s.ei p + 1) }
  match cell with
  | none => next
  | some f =>
    if flushes s p f then
      { next with
        newexternal := s.newexternal ++ smaller s.external s.newexternal f ++ [f]
        table := update s.table (place s (s.ei p)) (some (-f)) }
    else next

def move (s : State) (p : Writer) : Action → State
  | .start _ => s
  | .pick _ f =>
    if s.pc p = .pick ∧ f ∈ s.const.fps ∧ !s.history f then
      { goto s p .put with fp := update s.fp p f }
    else s
  | .finish _ =>
    if s.pc p = .pick ∧ ∀ f ∈ s.const.fps, s.history f then goto s p .done else s
  | .put _ =>
    if s.pc p = .put then
      { goto s p (if s.evict then .waitEv else .chkSnc) with
        index := update s.index p 0
        result := update s.result p false
        expected := update s.expected p (some s.const.limit)
        waitCnt := if s.evict then s.waitCnt + 1 else s.waitCnt }
    else s
  | .waitEv _ => if s.pc p = .waitEv ∧ !s.evict then goto s p .endWEv else s
  | .endWEv _ =>
    if s.pc p = .endWEv then { goto s p .put with waitCnt := s.waitCnt - 1 } else s
  | .chkSnc _ =>
    if s.pc p = .chkSnc then goto s p (if s.external = [] then .insrt else .cntns) else s
  | .cntns _ =>
    if s.pc p = .cntns then
      if s.index p < s.const.limit then
        if isMatch (s.fp p) (s.table (probe s p)) then goto s p .pick
        else if s.table (probe s p) = none then
          { goto s p .onSnc with
            expected := update s.expected p (lower (s.expected p) (s.index p)) }
        else
          { s with
            expected := if isMarked (s.table (probe s p)) then
                update s.expected p (lower (s.expected p) (s.index p))
              else s.expected
            index := update s.index p (s.index p + 1) }
      else goto s p .onSnc
    else s
  | .onSnc _ =>
    if s.pc p = .onSnc then
      if s.fp p ∈ s.external then goto s p .pick
      else
        { goto s p .insrt with
          index := update s.index p ((s.expected p).getD 0)
          expected := update s.expected p (some (-1)) }
    else s
  | .insrt _ =>
    if s.pc p = .insrt then
      if s.index p < s.const.limit then
        let cell := s.table (probe s p)
        { goto s p (if cell = none ∨ (isMarked cell ∧ cell ≠ some (-s.fp p)) then .cas
            else .isMth) with
          expected := update s.expected p cell }
      else goto s p .tryEv
    else s
  | .isMth _ =>
    if s.pc p = .isMth then
      if isMatch (s.fp p) (s.table (probe s p)) then goto s p .pick
      else { goto s p .insrt with index := update s.index p (s.index p + 1) }
    else s
  | .cas _ =>
    if s.pc p = .cas then
      if s.table (probe s p) = s.expected p then
        { goto s p .pick with
          table := update s.table (probe s p) (some (s.fp p))
          result := update s.result p true
          history := update s.history (s.fp p) true }
      else { goto s p .insrt with result := update s.result p false }
    else s
  | .tryEv _ =>
    if s.pc p = .tryEv then
      { goto s p (if s.evict then .put else .waitIns) with evict := true }
    else s
  | .waitIns _ =>
    if s.pc p = .waitIns ∧ s.waitCnt = s.const.writers - 1 + s.const.readers then
      { goto s p .strIns with
        stack := update s.stack p (⟨s.ei p, s.ej p, s.lo p⟩ :: s.stack p)
        ei := update s.ei p 1
        ej := update s.ej p 1
        lo := update s.lo p (some 0) }
    else s
  | .endEv _ => if s.pc p = .endEv then { goto s p .put with evict := false } else s
  | .strIns _ =>
    if s.pc p = .strIns then
      if s.ei p ≤ last s then
        { goto s p .nestedIns with lo := update s.lo p (s.table (place s (s.ei p + 1))) }
      else { goto s p .flush with ei := update s.ei p 1 }
    else s
  | .nestedIns _ =>
    if s.pc p = .nestedIns then
      if s.const.compare (s.lo p) (place s (s.ei p + 1)) (s.table (place s (s.ej p)))
          (place s (s.ej p)) ≤ -1 then
        { goto s p (if s.ej p = 0 then .set else .nestedIns) with
          table := update s.table (place s (s.ej p + 1)) (s.table (place s (s.ej p)))
          ej := update s.ej p (s.ej p - 1) }
      else goto s p .set
    else s
  | .set _ =>
    if s.pc p = .set then
      { goto s p .strIns with
        table := update s.table (place s (s.ej p + 1)) (s.lo p)
        ej := update s.ej p (s.ei p + 1)
        ei := update s.ei p (s.ei p + 1) }
    else s
  | .flush _ =>
    if s.pc p = .flush then
      if s.ei p ≤ last s then flushed s p
      else
        { goto s p .rtrn with
          external := s.newexternal ++ larger s.external s.newexternal
          newexternal := [] }
    else s
  | .rtrn _ =>
    match s.pc p, s.stack p with
    | .rtrn, frame :: rest =>
      { goto s p .endEv with
        stack := update s.stack p rest
        ei := update s.ei p frame.ei
        ej := update s.ej p frame.ej
        lo := update s.lo p frame.lo }
    | _, _ => s

def actor : Action → Option Writer
  | .start _ => none
  | .pick p _ | .finish p | .put p | .waitEv p | .endWEv p | .chkSnc p | .cntns p | .onSnc p
  | .insrt p | .isMth p | .cas p | .tryEv p | .waitIns p | .endEv p | .strIns p | .nestedIns p
  | .set p | .flush p | .rtrn p => some p

def step (s : State) (a : Action) : State :=
  match a, actor a with
  | .start c, _ => if s.started ∨ ¬ c.valid then s else begun c
  | a, some p => if s.started ∧ p < s.const.writers then move s p a else s
  | _, none => s

def held (s : State) (f : Fingerprint) : Prop :=
  (∃ i, 0 ≤ i ∧ i ≤ s.const.limit ∧ isMatch f (s.table (s.const.idx f i))) ∨
    f ∈ s.external ∨
    ((∃ p, p < s.const.writers ∧ s.lo p = some f) ∧ s.evict)

def contains (s : State) : Prop :=
  (∀ f, s.history f → held s f) ∧ ∀ f ∈ s.const.fps, !s.history f → ¬ held s f

def duplicates (s : State) : Prop :=
  !s.evict → ∀ i j f g, 1 ≤ i → i < j → j ≤ s.const.size → s.table i = some f →
    s.table j = some g → f ≠ g ∧ f ≠ -g

def sorted (s : State) : Prop :=
  s.external.Pairwise (· < ·) ∧ s.newexternal.Pairwise (· < ·)

def tabled (s : State) (f g : Fingerprint) : Prop :=
  ∃ i, 0 ≤ i ∧ i ≤ s.const.limit ∧ s.table (s.const.idx f i) = some g

def consistent (s : State) : Prop :=
  !s.evict → ∀ f, s.history f →
    (tabled s f f → f ∉ s.external) ∧ (tabled s f (-f) → f ∈ s.external) ∧
      (¬ tabled s f f → f ∈ s.external)

def complete_as_safety (s : State) : Prop :=
  ∀ p, p < s.const.writers → s.pc p = .done → ∀ f, s.history f ↔ f ∈ s.const.fps

end OpenAddressing
