# /// script
# requires-python = ">=3.11"
# ///
import shutil
from pathlib import Path

from protocols_raft_tlc import compared, printed, walked

MODEL = Path(__file__).resolve().parent / "protocols" / "HashicorpRaft.lean"
RQ, RP, AQ, AP = "RequestVoteRequest", "RequestVoteResponse", "AppendEntriesRequest", "AppendEntriesResponse"


def r(t, s, d, n, x=None):
    return ("recv", t, s, d, n, x)


def app(a, b, t):
    return [("ReplicateEntries", a, b), r(AQ, a, b, t), r(AP, b, a, t)]


def vote(a, b, t):
    return [r(RQ, a, b, t), ("CompletePersistVote", b), r(RP, b, a, t)]


T = [
    ("Timeout", 1),
    *vote(1, 2, 1),
    ("BecomeLeader", 1),
    ("ClientRequest", 1),
    *app(1, 2, 1),
    ("AdvanceCommitIndex", 1),
    ("ProposeConfigChange", 1, 3),
    *app(1, 2, 1),
    ("AdvanceCommitIndex", 1),
    ("SendHeartbeat", 1, 2),
    r(AQ, 1, 2, 1),
    r(AP, 2, 1, 1),
    ("CheckLeaderLease", 1),
    ("DiskBlock", 1),
    ("DiskUnblock", 1),
    *app(1, 3, 1),
    ("ProposeConfigChange", 1, 3),
    ("Timeout", 2),
    r(RQ, 2, 1, 2),
    r(RP, 1, 2, 2),
    ("Timeout", 1),
    *vote(1, 3, 3),
    ("BecomeLeader", 1),
    *app(1, 3, 3),
    ("ClientRequest", 1),
    ("Crash", 2),
    *app(1, 2, 3),
    *app(1, 2, 3),
    ("AdvanceCommitIndex", 1),
    ("ClientRequest", 1),
    ("Timeout", 2),
    r(RQ, 2, 1, 4),
    r(RP, 1, 2, 4),
    *vote(2, 3, 4),
    ("BecomeLeader", 2),
    ("ClientRequest", 2),
    *app(2, 1, 4),
    ("AdvanceCommitIndex", 2),
    ("ProposeConfigChange", 2, 3),
    *app(2, 1, 4),
    ("AdvanceCommitIndex", 2),
    ("ProposeConfigChange", 2, 2),
    *app(2, 1, 4),
    ("AdvanceCommitIndex", 2),
    ("Crash", 1),
    ("Timeout", 1),
    ("BecomeLeader", 1),
    ("ClientRequest", 1),
    ("AdvanceCommitIndex", 1),
    ("ProposeConfigChange", 1, 2),
    ("ReplicateEntries", 1, 2),
    ("ClientRequest", 1),
    ("ReplicateEntries", 1, 2),
    r(AQ, 1, 2, 5, 2),
    r(AQ, 1, 2, 5, 3),
    r(AP, 2, 1, 5, "max"),
    r(AP, 2, 1, 5),
    ("AdvanceCommitIndex", 1),
]


def tla(a):
    if a[0] == "recv":
        h = {
            RQ: "HandleRequestVoteRequest(m.mdest,m) /\\ persistVars' # persistVars",
            RP: "HandleRequestVoteResponse(m.mdest,m)",
            AQ: "HandleAppendEntriesRequest(m.mdest,m)",
            AP: "(HandleReplicateResponse(m.mdest,m) \\/ HandleHeartbeatResponse(m.mdest,m))",
        }[a[1]]
        x = (
            ""
            if a[5] is None
            else " /\\ \\A o \\in DOMAIN messages : (o.mtype=m.mtype /\\ o.msource=m.msource /\\ o.mdest=m.mdest /\\ o.mterm=m.mterm) => o.mmatchIndex <= m.mmatchIndex"
            if a[5] == "max"
            else f" /\\ Len(m.mentries)={a[5]}"
        )
        return f"\\E m \\in DOMAIN messages : m.mtype={a[1]} /\\ m.msource={a[2]} /\\ m.mdest={a[3]} /\\ m.mterm={a[4]}{x} /\\ {h}"
    if a[0] == "ClientRequest":
        return f"ClientRequest({a[1]},0)"
    return f"{a[0]}({','.join(map(str, a[1:]))})"


N = {
    "Timeout": "timeout",
    "BecomeLeader": "becomeLeader",
    "CompletePersistVote": "persistVote",
    "CheckLeaderLease": "checkLease",
    "DiskBlock": "diskBlock",
    "DiskUnblock": "diskUnblock",
    "Crash": "crash",
    "AdvanceCommitIndex": "advanceCommit",
    "ReplicateEntries": "replicate",
    "SendHeartbeat": "heartbeat",
    "ProposeConfigChange": "changeConfig",
}
K = {RQ: 0, RP: 1, AQ: 2, AP: 3}


def lean(a):
    if a[0] == "recv":
        return f"fun s => pick s {K[a[1]]} {a[2] - 1} {a[3] - 1} {a[4]} {'(fun _ _ => true)' if a[5] is None else 'latest' if a[5] == 'max' else f'(holds {a[5]})'}"
    if a[0] == "ClientRequest":
        return f"fun _ => some (.clientRequest {a[1] - 1} 0)"
    return "fun _ => some (." + N[a[0]] + " " + " ".join(str(x - 1) for x in a[1:]) + ")"


def run_tlc(bench, jars, L, W):
    d = W / "tla"
    d.mkdir()
    shutil.copy(bench / "benchmark/proof-from-scratch-module/HashicorpRaft/HashicorpRaft/HashicorpRaftRuntime.tla", d)
    cases = " [] ".join(f"pc={k} -> {tla(a)}" for k, a in enumerate(T))
    (d / "Count.tla").write_text(f"""---- MODULE Count ----
EXTENDS HashicorpRaftRuntime, TLC, FiniteSetsExt
Sum(op(_), S) == MapThenSumSet(op, S)
Who(x) == IF x = Nil THEN 0 ELSE x
Bit(b) == IF b THEN 1 ELSE 0
Members(S) == Sum(LAMBDA x : 2^x, S)
Entries(e) == Sum(LAMBDA k : k * (7 * e[k].term + (IF e[k].type = ConfigEntry THEN 11 * Members(e[k].config) ELSE 3)), 1..Len(e))
Role(x) == CASE x = Follower -> 0 [] x = Candidate -> 1 [] x = Leader -> 2
Heart(m) == Bit(m.msubtype = "heartbeat")
Body(m) == CASE m.mtype = RequestVoteRequest -> 100 + 5 * m.mlastLogTerm + 7 * m.mlastLogIndex
  [] m.mtype = RequestVoteResponse -> 200 + 5 * Bit(m.mvoteGranted)
  [] m.mtype = AppendEntriesRequest -> 300 + 5 * Heart(m) + 7 * m.mprevLogIndex + 11 * m.mprevLogTerm + 13 * Entries(m.mentries) + 17 * m.mcommitIndex
  [] m.mtype = AppendEntriesResponse -> 400 + 5 * Heart(m) + 7 * Bit(m.msuccess) + 11 * m.mmatchIndex
Mail == Sum(LAMBDA m : messages[m] * (Body(m) + 19 * m.msource + 23 * m.mdest + 29 * m.mterm), DOMAIN messages)
Events(E) == Sum(LAMBDA e : 31 * e.server + 37 * e.term + 41 * Entries(e.entries), E)
Pair(i, j) == nextIndex[i][j] + 3 * matchIndex[i][j] + 5 * Bit(j \\in votesGranted[i]) + 7 * Bit(j \\in leaseContact[i])
One(i) == currentTerm[i] + 2 * Who(votedFor[i]) + 3 * Role(state[i]) + 5 * Entries(log[i]) + 7 * commitIndex[i]
  + 11 * Bit(diskBlocked[i]) + 13 * Members(committedConfig[i]) + 17 * Members(latestConfig[i])
  + 19 * committedConfigIndex[i] + 23 * latestConfigIndex[i] + 29 * persistedTerm[i] + 31 * persistedVoteTerm[i]
  + 37 * Who(persistedVotedFor[i]) + 41 * (IF pendingVote[i] = Nil THEN 0 ELSE pendingVote[i].candidate + 5 * pendingVote[i].term)
  + 43 * Sum(LAMBDA j : (2 * j + 1) * Pair(i, j), Server)
Digest == Mail + 2 * Events(commitHistory) + 3 * Events(electionHistory) + Sum(LAMBDA i : (2 * i + 1) * One(i), Server)
VARIABLES pc, free
ASSUME \\A i \\in 1000..6000 : TLCSet(i,0)
CInit == Init /\\ pc=0 /\\ free=0
Trace == pc<{len(T)} /\\ free=0 /\\ (CASE {cases}) /\\ protocolVars' # protocolVars /\\ RecordEvents /\\ pc'=pc+1 /\\ free'=0
Free == free<{L} /\\ Next /\\ protocolVars' # protocolVars /\\ free'=free+1 /\\ pc'=pc
CNext == Trace \\/ Free
Seen == LET k==1000+pc*10+free IN TLCSet(k,TLCGet(k)+1) /\\ TLCSet(k+2500,(TLCGet(k+2500)+Digest) % 1000003)
Done == PrintT(<<"LEVELS",[i \\in 1..{(len(T) + 1) * 20} |-> TLCGet(IF i <= {(len(T) + 1) * 10} THEN 999+i ELSE 3499+i-{(len(T) + 1) * 10})]>>)
====
""")
    names = ["Follower", "Candidate", "Leader", "Nil", "ValueEntry", "ConfigEntry", RQ, RP, AQ, AP]
    (d / "Count.cfg").write_text(
        "CONSTANT Server={1,2,3}\nCONSTANT Values={0}\n"
        + "".join(f"CONSTANT {n}={n}\n" for n in names)
        + "INIT CInit\nNEXT CNext\nINVARIANT Seen\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Done\n"
    )
    c = [int(x) for x in printed(d, jars)]
    half = len(c) // 2
    return [[[c[k * 10 + at], c[half + k * 10 + at]] for at in range(L + 1)] for k in range(len(T) + 1)]


def small():
    s = MODEL.read_text().replace("HashicorpRaft", "Small")
    a = s.index("abbrev Bag :=")
    b = s.index("structure State")
    s = (
        s[:a]
        + """abbrev Bag := List Message
def count (b : Bag) (m : Message) : Nat := b.count m
def add (m : Message) (b : Bag) : Bag := m :: b
def remove (m : Message) (b : Bag) : Bag := b.erase m
def broadcast (i : Server) (voters : List Server) (term : Nat) (body : Body) (b : Bag) : Bag :=
  (voters.filter (· ≠ i)).map (fun j => ⟨i, j, term, body⟩) ++ b

"""
        + s[b:]
    )
    s = (
        s.replace("committed : Event → Bool", "committed : List Event")
        .replace("elected : Event → Bool", "elected : List Event")
        .replace("messages := fun _ => 0", "messages := []")
        .replace("committed := fun _ => false, elected := fun _ => false", "committed := [], elected := []")
    )
    a = s.index("def record")
    b = s.index("def step ")
    s = (
        s[:a]
        + """def insert (e : Event) (l : List Event) : List Event := if e ∈ l then l else e :: l
def record (s t : State) : State :=
  { t with
    committed := (List.range 3).foldl (fun l i => if s.commit i < t.commit i then
      insert ⟨i, t.term i, (t.log i).take (t.commit i)⟩ l else l) s.committed
    elected := (List.range 3).foldl (fun l i => if s.role i ≠ .leader ∧ t.role i = .leader then
      insert ⟨i, t.term i, t.log i⟩ l else l) s.elected }

"""
        + s[b:]
    )
    return s[: s.index("def election_safety")] + "end Small\n"


F1 = [
    "term",
    "vote",
    "role",
    "log",
    "commit",
    "blocked",
    "committedConfig",
    "latestConfig",
    "committedConfigIndex",
    "latestConfigIndex",
    "savedTerm",
    "savedVoteTerm",
    "savedVote",
    "pendingVote",
]
F2 = ["next", "matched", "granted", "contact"]


def run_lean(LEAN, L, W):
    fz = "".join(f"  let a_{f} := (three.map s.{f}).toArray\n" for f in F1) + "".join(
        f"  let a_{f} := (three.flatMap fun i => three.map (s.{f} i)).toArray\n" for f in F2
    )
    fz += (
        "  { s with\n"
        + "\n".join(
            [f"    {f} := fun i => a_{f}[i]!" for f in F1] + [f"    {f} := fun i j => a_{f}[3 * i + j]!" for f in F2]
        )
        + " }\n"
    )
    key = " ++ ".join(
        [f"toString (repr (three.map s.{f}))" for f in F1]
        + [f"toString (repr (three.map fun i => three.map (s.{f} i)))" for f in F2]
        + [
            f"toString ((s.{f}.map fun e => (repr e).pretty 100000).mergeSort (· ≤ ·))"
            for f in ("messages", "committed", "elected")
        ]
    )
    prog = (
        "import Std.Data.HashSet\n"
        + small()
        + f"""
namespace Small
def three : List Nat := [0,1,2]
instance : Inhabited Role := ⟨.follower⟩
def freeze (s : State) : State :=
{fz}
def key (s : State) : String := {key}
def sum (l : List Nat) : Nat := l.foldl (· + ·) 0
def members (l : List Server) : Nat := sum (l.map fun j => 2 ^ (j + 1))
def bit (b : Bool) : Nat := if b then 1 else 0
def who (x : Option Server) : Nat := match x with | some j => j + 1 | none => 0
def entriesD (l : List Entry) : Nat := sum ((List.range l.length).map fun k => match (l[k]? : Option Entry) with
  | some ⟨t, .config v⟩ => (k + 1) * (7 * t + 11 * members v)
  | some ⟨t, .value _⟩ => (k + 1) * (7 * t + 3)
  | none => 0)
def heart : Kind → Nat | .heartbeat => 1 | .replicate => 0
def bodyD : Body → Nat
  | .voteRequest t i => 100 + 5 * t + 7 * i
  | .voteResponse g => 200 + 5 * bit g
  | .appendRequest k p pt e c => 300 + 5 * heart k + 7 * p + 11 * pt + 13 * entriesD e + 17 * c
  | .appendResponse k ok i => 400 + 5 * heart k + 7 * bit ok + 11 * i
def eventsD (l : List Event) : Nat := sum (l.map fun e => 31 * (e.server + 1) + 37 * e.term + 41 * entriesD e.entries)
def roleD : Role → Nat | .follower => 0 | .candidate => 1 | .leader => 2
def digest (s : State) : Nat :=
  sum (s.messages.map fun m => bodyD m.body + 19 * (m.source + 1) + 23 * (m.dest + 1) + 29 * m.term) +
  2 * eventsD s.committed + 3 * eventsD s.elected + sum (three.map fun i => (2 * i + 3) * (
    s.term i + 2 * who (s.vote i) + 3 * roleD (s.role i) + 5 * entriesD (s.log i) + 7 * s.commit i +
    11 * bit (s.blocked i) + 13 * members (s.committedConfig i) + 17 * members (s.latestConfig i) +
    19 * s.committedConfigIndex i + 23 * s.latestConfigIndex i + 29 * s.savedTerm i + 31 * s.savedVoteTerm i +
    37 * who (s.savedVote i) + 41 * (match s.pendingVote i with | some b => b.candidate + 1 + 5 * b.term | none => 0) +
    43 * sum (three.map fun j => (2 * j + 3) * (s.next i j + 3 * s.matched i j + 5 * bit (s.granted i j) + 7 * bit (s.contact i j)))))
def kindOf : Body → Nat | .voteRequest .. => 0 | .voteResponse .. => 1 | .appendRequest .. => 2 | .appendResponse .. => 3
def index (m : Message) : Nat := match m.body with | .appendResponse _ _ i => i | _ => 0
def latest (l : List Message) (m : Message) : Bool := l.all fun o => index o ≤ index m
def holds (n : Nat) (_ : List Message) (m : Message) : Bool := match m.body with
  | .appendRequest _ _ _ e _ => e.length = n | _ => false
def pick (s : State) (k a b t : Nat) (f : List Message → Message → Bool) : Option Action :=
  let l := (s.messages.filter fun m => kindOf m.body = k ∧ m.source = a ∧ m.dest = b ∧ m.term = t).eraseDups
  match l.filter (f l) with
  | [m] => some (.receive m)
  | _ => none
def actions (s : State) : List Action :=
  (three.flatMap fun i => [.timeout i, .becomeLeader i, .persistVote i, .checkLease i, .diskBlock i, .diskUnblock i, .crash i, .advanceCommit i, .clientRequest i 0] ++
    three.flatMap fun j => [.replicate i j, .heartbeat i j, .changeConfig i j]) ++
  s.messages.eraseDups.flatMap fun m => [.receive m, .refuseVote m, .lose m]
def trace : List (State → Option Action) := [{", ".join(map(lean, T))}]
def out (l : Nat) (s0 : State) : List (List Nat) := Id.run do
  let mut front := #[s0]
  let mut r := [[1, digest s0 % 1000003]]
  for _ in [0:l] do
    let mut seen : Std.HashSet String := {{}}
    let mut next := #[]
    for s in front do
      let ks := key s
      for a in actions s do
        let t := freeze (step s a)
        let k := key t
        if k != ks && !seen.contains k then
          seen := seen.insert k
          next := next.push t
    front := next
    r := r ++ [[next.size, next.foldl (fun n t => (n + digest t) % 1000003) 0]]
  return r
end Small
open Small in
def main : IO Unit := do
  let mut s := freeze (step init (.start 3))
  let mut states := #[s]
  for f in trace do
    match f s with
    | none => throw (IO.userError s!"no single message at {{states.size}}")
    | some a =>
      let t := freeze (step s a)
      if key t == key s then throw (IO.userError s!"disabled at {{states.size}}")
      s := t
      states := states.push s
  let ts := states.map fun s => Task.spawn fun _ => out {L} s
  for t in ts do IO.println (toString t.get)
"""
    )
    return walked(prog, LEAN, W)


if __name__ == "__main__":
    compared(run_tlc, run_lean, T, lambda levels: sum(count for count, _ in levels))
