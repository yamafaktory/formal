namespace EtcdRaftFull

abbrev Server := Nat

inductive Role where
  | follower
  | candidate
  | leader
deriving DecidableEq, Repr

inductive Kind where
  | app
  | heartbeat
  | snapshot
deriving DecidableEq, Repr

structure Entry where
  term : Nat
  value : Nat
deriving DecidableEq, Repr

inductive Body where
  | voteRequest (lastTerm lastIndex : Nat)
  | voteResponse (granted : Bool)
  | appendRequest (kind : Kind) (prevIndex prevTerm : Nat) (entries : List Entry) (commit : Nat)
  | appendResponse (kind : Kind) (success : Bool) (index : Nat)
deriving DecidableEq, Repr

structure Message where
  source : Server
  dest : Server
  term : Nat
  body : Body
deriving DecidableEq, Repr

structure Event where
  server : Server
  term : Nat
  entries : List Entry
deriving DecidableEq, Repr

structure Durable where
  term : Nat
  vote : Option Server
  log : List Entry
  commit : Nat
deriving DecidableEq, Repr

abbrev Bag := Message → Nat

def count (b : Bag) (m : Message) : Nat := b m

def add (m : Message) (b : Bag) : Bag := fun x => if x = m then b x + 1 else b x

def remove (m : Message) (b : Bag) : Bag := fun x => if x = m then b x - 1 else b x

def moved (i : Server) (pending messages : Bag) : Bag :=
  fun x => if x.source = i then messages x + pending x else messages x

def cleared (i : Server) (pending : Bag) : Bag := fun x => if x.source = i then 0 else pending x

structure State where
  n : Nat
  messages : Bag
  pending : Bag
  term : Server → Nat
  role : Server → Role
  vote : Server → Option Server
  log : Server → List Entry
  commit : Server → Nat
  responded : Server → Server → Bool
  granted : Server → Server → Bool
  matched : Server → Server → Nat
  durable : Server → Durable
  committed : Event → Bool
  elected : Event → Bool

inductive Action where
  | start (n : Nat)
  | restart (i : Server)
  | timeout (i : Server)
  | requestVote (i j : Server)
  | becomeLeader (i : Server)
  | clientRequest (i : Server)
  | advanceCommit (i : Server)
  | appendEntries (i j : Server) (first last : Nat)
  | appendToSelf (i : Server)
  | heartbeat (i j : Server)
  | sendSnapshot (i j : Server) (index : Nat)
  | receive (m : Message)
  | ready (i : Server)
  | stepDown (i : Server)
  | duplicate (m : Message)
  | drop (m : Message)

def init : State :=
  { n := 0, messages := fun _ => 0, pending := fun _ => 0
    term := fun _ => 0, role := fun _ => .follower, vote := fun _ => none
    log := fun _ => [], commit := fun _ => 0
    responded := fun _ _ => false, granted := fun _ _ => false, matched := fun _ _ => 0
    durable := fun _ => ⟨0, none, [], 0⟩
    committed := fun _ => false, elected := fun _ => false }

def set {α : Type} (f : Server → α) (i : Server) (a : α) : Server → α :=
  fun j => if j = i then a else f j

def majority (n : Nat) (q : Server → Bool) : Bool :=
  decide (n < 2 * ((List.range n).filter q).length)

def termAt (log : List Entry) (index : Nat) : Nat :=
  if index = 0 then 0 else ((log[index - 1]?).map Entry.term).getD 0

def lastTerm (log : List Entry) : Nat := termAt log log.length

def slice (log : List Entry) (first last : Nat) : List Entry := (log.take last).drop (first - 1)

def agreed (s : State) (i : Server) : Nat → Nat
  | 0 => 0
  | k + 1 => if majority s.n (fun j => decide (k + 1 ≤ s.matched i j)) then k + 1 else agreed s i k

def sendAppend (s : State) (kind : Kind) (i j : Server) (first last : Nat) : State :=
  if i ≠ j ∧ first ≤ last ∧ s.role i = .leader ∧ j < s.n then
    let upto := min (s.log i).length (last - 1)
    let commit := if kind = .heartbeat then min (s.commit i) (s.matched i j)
      else min (s.commit i) upto
    { s with
      pending := add ⟨i, j, s.term i, .appendRequest kind (first - 1) (termAt (s.log i) (first - 1))
        (slice (s.log i) first upto) commit⟩ s.pending }
  else s

def reply (s : State) (response request : Message) : State :=
  { s with pending := add response s.pending, messages := remove request s.messages }

def follow (s : State) (i : Server) (t : Nat) : State :=
  { s with
    term := set s.term i t
    role := set s.role i .follower
    vote := if s.term i = t then s.vote else set s.vote i none }

def noConflict (log : List Entry) (prev : Nat) (entries : List Entry) : Bool :=
  decide (prev ≤ log.length) && (List.range entries.length).all fun k =>
    decide (log.length < prev + k + 1) || termAt log (prev + k + 1) == termAt entries (k + 1)

def receiveVoteRequest (s : State) (m : Message) (i : Server) (lastT lastI : Nat) : State :=
  let grant := decide (m.term = s.term i ∧
    (lastTerm (s.log i) < lastT ∨ lastT = lastTerm (s.log i) ∧ (s.log i).length ≤ lastI) ∧
    (s.vote i = none ∨ s.vote i = some m.source))
  let s := if grant then { s with vote := set s.vote i (some m.source) } else s
  reply s ⟨i, m.source, s.term i, .voteResponse grant⟩ m

def receiveVoteResponse (s : State) (m : Message) (i : Server) (granted : Bool) : State :=
  { s with
    responded := set s.responded i fun j => j == m.source || s.responded i j
    granted := if granted then set s.granted i fun j => j == m.source || s.granted i j
      else s.granted
    messages := remove m s.messages }

def accept (s : State) (m : Message) (i : Server) (kind : Kind) (prev : Nat)
    (entries : List Entry) (commit : Nat) : State :=
  let upto := prev + entries.length
  if prev + 1 ≤ s.commit i then
    reply { s with
      commit := if kind = .heartbeat then set s.commit i (max (s.commit i) commit) else s.commit }
      ⟨i, m.source, s.term i,
        .appendResponse kind true (if kind = .heartbeat then upto else s.commit i)⟩ m
  else if entries = [] ∨ upto ≤ (s.log i).length ∧ noConflict (s.log i) prev entries then
    reply { s with commit := set s.commit i (max (s.commit i) (min commit upto)) }
      ⟨i, m.source, s.term i, .appendResponse kind true upto⟩ m
  else if noConflict (s.log i) prev entries then
    { s with log := set s.log i (s.log i ++ entries.drop ((s.log i).length - prev)) }
  else { s with log := set s.log i (s.log i).dropLast }

def receiveAppendRequest (s : State) (m : Message) (i : Server) (kind : Kind)
    (prev prevTerm : Nat) (entries : List Entry) (commit : Nat) : State :=
  let logOk := prev = 0 ∨ prev ≤ (s.log i).length ∧ prevTerm = termAt (s.log i) prev
  if m.term < s.term i ∨ s.role i = .follower ∧ ¬ logOk then
    reply s ⟨i, m.source, s.term i, .appendResponse .app false 0⟩ m
  else if s.role i = .candidate then { s with role := set s.role i .follower }
  else if s.role i = .follower then accept s m i kind prev entries commit
  else s

def receiveAppendResponse (s : State) (m : Message) (i : Server) (success : Bool) (index : Nat) :
    State :=
  { s with
    matched := if success then
        set s.matched i (set (s.matched i) m.source (max (s.matched i m.source) index))
      else s.matched
    messages := remove m s.messages }

def receiveMessage (s : State) (m : Message) : State :=
  let i := m.dest
  if s.term i < m.term then follow s i m.term
  else match m.body with
    | .voteRequest lastT lastI => receiveVoteRequest s m i lastT lastI
    | .appendRequest kind prev prevTerm entries commit =>
      receiveAppendRequest s m i kind prev prevTerm entries commit
    | .voteResponse granted =>
      if m.term < s.term i then { s with messages := remove m s.messages }
      else receiveVoteResponse s m i granted
    | .appendResponse _ success index =>
      if m.term < s.term i then { s with messages := remove m s.messages }
      else receiveAppendResponse s m i success index

def protocolStep (s : State) (a : Action) : State :=
  match a with
  | .start n => if s.n = 0 then { s with n := n } else s
  | .restart i =>
    { s with
      role := set s.role i .follower
      responded := set s.responded i fun _ => false
      granted := set s.granted i fun _ => false
      matched := set s.matched i fun _ => 0
      pending := cleared i s.pending
      term := set s.term i (s.durable i).term
      commit := set s.commit i (s.durable i).commit
      vote := set s.vote i (s.durable i).vote
      log := set s.log i (s.durable i).log }
  | .timeout i =>
    if s.role i ≠ .leader ∧ i < s.n then
      { s with
        role := set s.role i .candidate
        term := set s.term i (s.term i + 1)
        vote := set s.vote i (some i)
        responded := set s.responded i fun _ => false
        granted := set s.granted i fun _ => false }
    else s
  | .requestVote i j =>
    if s.role i = .candidate ∧ j < s.n ∧ s.responded i j = false then
      { s with
        pending := add ⟨i, j, s.term i,
          if i = j then .voteResponse true
          else .voteRequest (lastTerm (s.log i)) (s.log i).length⟩ s.pending }
    else s
  | .becomeLeader i =>
    if s.role i = .candidate ∧ majority s.n (s.granted i) then
      { s with
        role := set s.role i .leader
        matched := set s.matched i fun j => if j = i then (s.log i).length else 0 }
    else s
  | .clientRequest i =>
    if s.role i = .leader then { s with log := set s.log i (s.log i ++ [⟨s.term i, 0⟩]) } else s
  | .advanceCommit i =>
    let k := agreed s i (s.log i).length
    if s.role i = .leader ∧ 0 < k ∧ termAt (s.log i) k = s.term i then
      { s with commit := set s.commit i (max (s.commit i) k) }
    else s
  | .appendEntries i j first last =>
    if s.matched i j < first ∧ first ≤ (s.log i).length + 1 ∧ last ≤ (s.log i).length + 1 then
      sendAppend s .app i j first last
    else s
  | .appendToSelf i =>
    if s.role i = .leader then
      { s with
        pending := add ⟨i, i, s.term i, .appendResponse .app true (s.log i).length⟩ s.pending }
    else s
  | .heartbeat i j => sendAppend s .heartbeat i j 1 1
  | .sendSnapshot i j index =>
    if 0 < index ∧ index ≤ s.commit i then sendAppend s .snapshot i j 1 (index + 1) else s
  | .receive m => if 0 < count s.messages m then receiveMessage s m else s
  | .ready i =>
    { s with
      durable := set s.durable i ⟨s.term i, s.vote i, s.log i, s.commit i⟩
      messages := moved i s.pending s.messages
      pending := cleared i s.pending }
  | .stepDown i => if s.role i ≠ .follower then { s with role := set s.role i .follower } else s
  | .duplicate m =>
    if count s.messages m = 1 then { s with messages := add m s.messages } else s
  | .drop m => if count s.messages m = 1 then { s with messages := remove m s.messages } else s

def record (s t : State) : State :=
  { t with
    committed := fun e => s.committed e || decide (s.commit e.server < t.commit e.server ∧
      e = ⟨e.server, t.term e.server, (t.log e.server).take (t.commit e.server)⟩)
    elected := fun e => s.elected e || decide (s.role e.server ≠ .leader ∧
      t.role e.server = .leader ∧ e = ⟨e.server, t.term e.server, t.log e.server⟩) }

def step (s : State) (a : Action) : State := record s (protocolStep s a)

def decided (s : State) (i : Server) : List Entry := (s.log i).take (s.commit i)

def log_inv (s : State) : Prop :=
  ∀ i j, decided s i <+: decided s j ∨ decided s j <+: decided s i

def more_than_one_leader (s : State) : Prop :=
  ∀ i j, s.term i = s.term j → s.role i = .leader → s.role j = .leader → i = j

def election_safety (s : State) : Prop :=
  ∀ i j k, s.role i = .leader → 0 < k → k ≤ (s.log j).length →
    termAt (s.log j) k = s.term i →
    ∃ l, k ≤ l ∧ l ≤ (s.log i).length ∧ termAt (s.log i) l = s.term i

def log_matching (s : State) : Prop :=
  ∀ i j k, 0 < k → k ≤ (s.log i).length → k ≤ (s.log j).length →
    termAt (s.log i) k = termAt (s.log j) k → (s.log i).take k = (s.log j).take k

def quorum_log (s : State) : Prop :=
  ∀ i q, majority s.n q = true → ∃ j, j < s.n ∧ q j = true ∧ decided s i <+: s.log j

def more_up_to_date (s : State) : Prop :=
  ∀ i q, majority s.n q = true →
    (∀ j, j < s.n → q j = true → lastTerm (s.log j) < lastTerm (s.log i) ∨
      lastTerm (s.log i) = lastTerm (s.log j) ∧ (s.log j).length ≤ (s.log i).length) →
    ∀ j, decided s j <+: s.log i

def leader_completeness (s : State) : Prop :=
  ∀ c e, s.committed c = true → s.elected e = true → c.term < e.term → c.entries <+: e.entries

def committed_is_durable (s : State) : Prop :=
  ∀ i, s.role i = .leader → s.commit i ≤ (s.durable i).log.length

end EtcdRaftFull
