namespace HashicorpRaft

abbrev Server := Nat

inductive Role where
  | follower
  | candidate
  | leader
deriving DecidableEq, Repr

inductive Kind where
  | replicate
  | heartbeat
deriving DecidableEq, Repr

inductive Data where
  | value (v : Nat)
  | config (voters : List Server)
deriving DecidableEq, Repr

structure Entry where
  term : Nat
  data : Data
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

structure Ballot where
  candidate : Server
  term : Nat
deriving DecidableEq, Repr

abbrev Bag := Message → Nat

def count (b : Bag) (m : Message) : Nat := b m

def add (m : Message) (b : Bag) : Bag := fun x => if x = m then b x + 1 else b x

def remove (m : Message) (b : Bag) : Bag := fun x => if x = m then b x - 1 else b x

def broadcast (i : Server) (voters : List Server) (term : Nat) (body : Body) (b : Bag) : Bag :=
  fun x => if x.dest ∈ voters ∧ x.dest ≠ i ∧ x = ⟨i, x.dest, term, body⟩ then b x + 1 else b x

structure State where
  n : Nat
  messages : Bag
  term : Server → Nat
  vote : Server → Option Server
  role : Server → Role
  log : Server → List Entry
  commit : Server → Nat
  next : Server → Server → Nat
  matched : Server → Server → Nat
  granted : Server → Server → Bool
  contact : Server → Server → Bool
  blocked : Server → Bool
  committedConfig : Server → List Server
  latestConfig : Server → List Server
  committedConfigIndex : Server → Nat
  latestConfigIndex : Server → Nat
  savedTerm : Server → Nat
  savedVoteTerm : Server → Nat
  savedVote : Server → Option Server
  pendingVote : Server → Option Ballot
  committed : Event → Bool
  elected : Event → Bool

inductive Action where
  | start (n : Nat)
  | timeout (i : Server)
  | becomeLeader (i : Server)
  | persistVote (i : Server)
  | checkLease (i : Server)
  | diskBlock (i : Server)
  | diskUnblock (i : Server)
  | crash (i : Server)
  | advanceCommit (i : Server)
  | clientRequest (i : Server) (value : Nat)
  | replicate (i j : Server)
  | heartbeat (i j : Server)
  | changeConfig (i j : Server)
  | receive (m : Message)
  | refuseVote (m : Message)
  | lose (m : Message)

def init : State :=
  { n := 0, messages := fun _ => 0
    term := fun _ => 0, vote := fun _ => none, role := fun _ => .follower
    log := fun _ => [], commit := fun _ => 0
    next := fun _ _ => 1, matched := fun _ _ => 0
    granted := fun _ _ => false, contact := fun _ _ => false, blocked := fun _ => false
    committedConfig := fun _ => [], latestConfig := fun _ => []
    committedConfigIndex := fun _ => 0, latestConfigIndex := fun _ => 0
    savedTerm := fun _ => 0, savedVoteTerm := fun _ => 0, savedVote := fun _ => none
    pendingVote := fun _ => none
    committed := fun _ => false, elected := fun _ => false }

def set {α : Type} (f : Server → α) (i : Server) (a : α) : Server → α :=
  fun j => if j = i then a else f j

def quorum (voters : List Server) (q : Server → Bool) : Bool :=
  decide (voters.length < 2 * (voters.filter q).length)

def termAt (log : List Entry) (index : Nat) : Nat :=
  if index = 0 then 0 else ((log[index - 1]?).map Entry.term).getD 0

def lastTerm (log : List Entry) : Nat := termAt log log.length

def configOf (log : List Entry) (index : Nat) : Option (List Server) :=
  match log[index - 1]? with
  | some ⟨_, .config voters⟩ => if index = 0 then none else some voters
  | _ => none

def configIndices (log : List Entry) : List Nat :=
  (List.range (log.length + 1)).filter fun k => (configOf log k).isSome

def lastConfigIndex (log : List Entry) : Nat := (configIndices log).getLast?.getD 0

def previousConfigIndex (log : List Entry) : Nat := (configIndices log).dropLast.getLast?.getD 0

def configAt (n : Nat) (log : List Entry) (index : Nat) : List Server :=
  if index = 0 then List.range n else (configOf log index).getD []

def merge (log : List Entry) (prev : Nat) : List Entry → List Entry
  | [] => log
  | e :: rest =>
    if prev < log.length ∧ termAt log (prev + 1) = e.term then merge log (prev + 1) rest
    else log.take prev ++ e :: rest

def reply (s : State) (response request : Message) : State :=
  { s with messages := add response (remove request s.messages) }

def raiseTerm (s : State) (i : Server) (t : Nat) : State :=
  if s.term i < t then
    { s with
      term := set s.term i t
      vote := set s.vote i none
      savedTerm := set s.savedTerm i t }
  else s

def upToDate (s : State) (i : Server) (lastT lastI : Nat) : Bool :=
  decide (lastTerm (s.log i) < lastT ∨ lastT = lastTerm (s.log i) ∧ (s.log i).length ≤ lastI)

def receiveVoteRequest (s : State) (m : Message) (i : Server) (lastT lastI : Nat) : State :=
  if s.pendingVote i = none ∧ m.source ∈ s.latestConfig i then
    if s.term i < m.term ∧ upToDate s i lastT lastI then
      { s with
        term := set s.term i m.term
        vote := set s.vote i (some m.source)
        role := set s.role i .follower
        savedTerm := set s.savedTerm i m.term
        pendingVote := set s.pendingVote i (some ⟨m.source, m.term⟩)
        messages := remove m s.messages }
    else if m.term = s.term i ∧ upToDate s i lastT lastI ∧
        (s.vote i = none ∨ s.vote i = some m.source) then
      reply { s with
        vote := set s.vote i (some m.source)
        savedVoteTerm := set s.savedVoteTerm i m.term
        savedVote := set s.savedVote i (some m.source) }
        ⟨i, m.source, s.term i, .voteResponse true⟩ m
    else
      let role := if s.term i < m.term then set s.role i .follower else s.role
      reply { raiseTerm s i m.term with role := role }
        ⟨i, m.source, max (s.term i) m.term, .voteResponse false⟩ m
  else s

def receiveVoteResponse (s : State) (m : Message) (i : Server) (granted : Bool) : State :=
  if s.role i = .candidate then
    if s.term i < m.term then
      { raiseTerm s i m.term with
        role := set s.role i .follower
        messages := remove m s.messages }
    else
      { s with
        granted := if m.term = s.term i ∧ granted then
            set s.granted i fun j => j == m.source || s.granted i j
          else s.granted
        messages := remove m s.messages }
  else s

def receiveAppendRequest (s : State) (m : Message) (i : Server) (kind : Kind)
    (prev prevTerm : Nat) (entries : List Entry) (commit : Nat) : State :=
  let logOk := prev = 0 ∨ prev ≤ (s.log i).length ∧ termAt (s.log i) prev = prevTerm
  if s.pendingVote i = none ∨ kind = .heartbeat then
    if m.term < s.term i then
      reply s ⟨i, m.source, s.term i, .appendResponse kind false 0⟩ m
    else if logOk then
      let log := merge (s.log i) prev entries
      let latest := lastConfigIndex log
      let upto := if s.commit i < commit then min commit log.length else s.commit i
      let settled := if latest ≤ upto then latest
        else max (previousConfigIndex log) (min (s.committedConfigIndex i) latest)
      reply { raiseTerm s i m.term with
        role := set s.role i .follower
        log := set s.log i log
        commit := set s.commit i upto
        latestConfig := set s.latestConfig i (configAt s.n log latest)
        latestConfigIndex := set s.latestConfigIndex i latest
        committedConfig := set s.committedConfig i (configAt s.n log settled)
        committedConfigIndex := set s.committedConfigIndex i settled }
        ⟨i, m.source, m.term, .appendResponse kind true (prev + entries.length)⟩ m
    else
      reply { raiseTerm s i m.term with role := set s.role i .follower }
        ⟨i, m.source, m.term, .appendResponse kind false 0⟩ m
  else s

def receiveAppendResponse (s : State) (m : Message) (i : Server) (kind : Kind) (success : Bool)
    (index : Nat) : State :=
  let heard := set s.contact i fun j => j == m.source || s.contact i j
  if s.role i = .leader then
    if kind = .heartbeat then { s with contact := heard, messages := remove m s.messages }
    else if s.term i < m.term then
      { raiseTerm s i m.term with
        role := set s.role i .follower
        contact := set s.contact i fun _ => false
        messages := remove m s.messages }
    else if m.term < s.term i then { s with messages := remove m s.messages }
    else if success then
      { s with
        next := set s.next i (set (s.next i) m.source (max (s.next i m.source) (index + 1)))
        matched := set s.matched i (set (s.matched i) m.source (max (s.matched i m.source) index))
        contact := heard
        messages := remove m s.messages }
    else
      { s with
        next := set s.next i (set (s.next i) m.source (max 1 (s.next i m.source - 1)))
        messages := remove m s.messages }
  else s

def receiveMessage (s : State) (m : Message) : State :=
  match m.body with
  | .voteRequest lastT lastI => receiveVoteRequest s m m.dest lastT lastI
  | .voteResponse granted => receiveVoteResponse s m m.dest granted
  | .appendRequest kind prev prevTerm entries commit =>
    receiveAppendRequest s m m.dest kind prev prevTerm entries commit
  | .appendResponse kind success index => receiveAppendResponse s m m.dest kind success index

def refuse (s : State) (m : Message) : State :=
  match m.body with
  | .voteRequest _ _ =>
    if s.pendingVote m.dest = none ∧ m.source ∈ s.latestConfig m.dest ∧
        s.role m.dest = .follower then
      reply s ⟨m.dest, m.source, s.term m.dest, .voteResponse false⟩ m
    else s
  | _ => s

def agreed (s : State) (i : Server) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if s.commit i < k + 1 ∧ termAt (s.log i) (k + 1) = s.term i ∧
        quorum (s.latestConfig i) (fun j => j == i || decide (k + 1 ≤ s.matched i j)) then k + 1
    else agreed s i k

def toggled (n : Nat) (voters : List Server) (j : Server) : List Server :=
  (List.range n).filter fun k => decide (k ∈ voters) != decide (k = j)

def protocolStep (s : State) (a : Action) : State :=
  match a with
  | .start n =>
    if s.n = 0 then
      { s with n := n, committedConfig := fun _ => List.range n, latestConfig := fun _ => List.range n }
    else s
  | .timeout i =>
    if s.role i ≠ .leader ∧ i ∈ s.latestConfig i ∧ s.pendingVote i = none then
      let t := s.term i + 1
      { s with
        term := set s.term i t
        role := set s.role i .candidate
        vote := set s.vote i (some i)
        granted := set s.granted i fun j => j == i
        savedTerm := set s.savedTerm i t
        savedVoteTerm := set s.savedVoteTerm i t
        savedVote := set s.savedVote i (some i)
        messages := broadcast i (s.latestConfig i) t
          (.voteRequest (lastTerm (s.log i)) (s.log i).length) s.messages }
    else s
  | .becomeLeader i =>
    if s.role i = .candidate ∧ quorum (s.latestConfig i) (s.granted i) then
      { s with
        role := set s.role i .leader
        next := set s.next i fun _ => (s.log i).length + 1
        matched := set s.matched i fun _ => 0
        contact := set s.contact i fun _ => false }
    else s
  | .persistVote i =>
    match s.pendingVote i with
    | some ballot =>
      { s with
        savedVoteTerm := set s.savedVoteTerm i ballot.term
        savedVote := set s.savedVote i (some ballot.candidate)
        pendingVote := set s.pendingVote i none
        messages := add ⟨i, ballot.candidate, ballot.term, .voteResponse true⟩ s.messages }
    | none => s
  | .checkLease i =>
    if s.role i = .leader then
      { s with
        role := if quorum (s.latestConfig i) (fun j => j == i || s.contact i j) then s.role
          else set s.role i .follower
        contact := set s.contact i fun _ => false }
    else s
  | .diskBlock i => { s with blocked := set s.blocked i true }
  | .diskUnblock i => { s with blocked := set s.blocked i false }
  | .crash i =>
    let latest := lastConfigIndex (s.log i)
    let settled := previousConfigIndex (s.log i)
    { s with
      role := set s.role i .follower
      commit := set s.commit i 0
      next := set s.next i fun _ => 1
      matched := set s.matched i fun _ => 0
      granted := set s.granted i fun _ => false
      contact := set s.contact i fun _ => false
      blocked := set s.blocked i false
      term := set s.term i (s.savedTerm i)
      vote := set s.vote i (if s.savedVoteTerm i = s.savedTerm i then s.savedVote i else none)
      pendingVote := set s.pendingVote i none
      latestConfig := set s.latestConfig i (configAt s.n (s.log i) latest)
      latestConfigIndex := set s.latestConfigIndex i latest
      committedConfig := set s.committedConfig i (configAt s.n (s.log i) settled)
      committedConfigIndex := set s.committedConfigIndex i settled }
  | .advanceCommit i =>
    let k := agreed s i (s.log i).length
    if s.role i = .leader ∧ 0 < k then
      let settled := if s.latestConfigIndex i ≤ k then s.latestConfigIndex i
        else s.committedConfigIndex i
      let voters := configAt s.n (s.log i) settled
      { s with
        commit := set s.commit i k
        committedConfigIndex := set s.committedConfigIndex i settled
        committedConfig := set s.committedConfig i voters
        role := if i ∈ voters then s.role else set s.role i .follower }
    else s
  | .clientRequest i value =>
    if s.role i = .leader ∧ s.blocked i = false then
      { s with log := set s.log i (s.log i ++ [⟨s.term i, .value value⟩]) }
    else s
  | .replicate i j =>
    if s.role i = .leader ∧ i ≠ j ∧ j < s.n ∧ s.blocked i = false then
      let prev := s.next i j - 1
      { s with
        messages := add ⟨i, j, s.term i, .appendRequest .replicate prev (termAt (s.log i) prev)
          ((s.log i).drop prev) (s.commit i)⟩ s.messages }
    else s
  | .heartbeat i j =>
    if s.role i = .leader ∧ i ≠ j ∧ j < s.n then
      { s with messages := add ⟨i, j, s.term i, .appendRequest .heartbeat 0 0 [] 0⟩ s.messages }
    else s
  | .changeConfig i j =>
    let old := s.latestConfig i
    if s.role i = .leader ∧ s.blocked i = false ∧
        s.committedConfigIndex i = s.latestConfigIndex i ∧ 0 < s.commit i ∧
        termAt (s.log i) (s.commit i) = s.term i ∧ j < s.n ∧ (j ∈ old → 1 < old.length) then
      let voters := toggled s.n old j
      { s with
        log := set s.log i (s.log i ++ [⟨s.term i, .config voters⟩])
        latestConfig := set s.latestConfig i voters
        latestConfigIndex := set s.latestConfigIndex i ((s.log i).length + 1)
        matched := set s.matched i fun k => if k ∈ voters ∧ k ∈ old then s.matched i k else 0 }
    else s
  | .receive m => if 0 < count s.messages m then receiveMessage s m else s
  | .refuseVote m => if 0 < count s.messages m then refuse s m else s
  | .lose m => { s with messages := remove m s.messages }

def record (s t : State) : State :=
  { t with
    committed := fun e => s.committed e || decide (s.commit e.server < t.commit e.server ∧
      e = ⟨e.server, t.term e.server, (t.log e.server).take (t.commit e.server)⟩)
    elected := fun e => s.elected e || decide (s.role e.server ≠ .leader ∧
      t.role e.server = .leader ∧ e = ⟨e.server, t.term e.server, t.log e.server⟩) }

def step (s : State) (a : Action) : State := record s (protocolStep s a)

def election_safety (s : State) : Prop :=
  ∀ a b, s.elected a = true → s.elected b = true → a.term = b.term → a.server = b.server

def log_matching (s : State) : Prop :=
  ∀ i j k, 0 < k → k ≤ (s.log i).length → k ≤ (s.log j).length →
    termAt (s.log i) k = termAt (s.log j) k → (s.log i).take k = (s.log j).take k

def leader_completeness (s : State) : Prop :=
  ∀ c e, s.committed c = true → s.elected e = true → c.term < e.term → c.entries <+: e.entries

def state_machine_safety (s : State) : Prop :=
  ∀ a b, s.committed a = true → s.committed b = true →
    a.entries <+: b.entries ∨ b.entries <+: a.entries

def committed_entries_preserved (s : State) : Prop :=
  ∀ c, s.committed c = true → c.entries <+: s.log c.server

def configuration_safety (s : State) : Prop :=
  ∀ i, s.role i = .leader →
    ((configIndices (s.log i)).filter fun k =>
      decide (max (s.commit i) (s.committedConfigIndex i) < k)).length ≤ 1

end HashicorpRaft
