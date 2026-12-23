# /// script
# requires-python = ">=3.11"
# ///
import argparse
import json
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

MODEL = Path(__file__).resolve().parent / "protocols" / "EtcdRaftFull.lean"
RQ, RP, AQ, AP = "RequestVoteRequest", "RequestVoteResponse", "AppendEntriesRequest", "AppendEntriesResponse"


def r(t, s, d, n):
    return ("recv", t, s, d, n)


T = [
    ("Timeout", 1),
    ("RequestVote", 1, 1),
    ("RequestVote", 1, 2),
    ("Ready", 1),
    r(RP, 1, 1, 1),
    r(RQ, 1, 2, 1),
    r(RQ, 1, 2, 1),
    ("Ready", 2),
    r(RP, 2, 1, 1),
    ("BecomeLeader", 1),
    ("ClientRequest", 1),
    ("AppendEntries", 1, 2, 1, 2),
    ("Ready", 1),
    ("ClientRequest", 1),
    ("Timeout", 3),
    ("Timeout", 3),
    ("RequestVote", 3, 3),
    ("RequestVote", 3, 2),
    ("Ready", 3),
    r(RP, 3, 3, 2),
    r(RQ, 3, 2, 2),
    r(RQ, 3, 2, 2),
    ("Ready", 2),
    r(RP, 2, 3, 2),
    ("BecomeLeader", 3),
    ("ClientRequest", 3),
    ("AppendEntriesToSelf", 3),
    ("AppendEntries", 3, 1, 1, 2),
    ("AppendEntries", 3, 2, 1, 2),
    ("Ready", 3),
    r(AP, 3, 3, 2),
    r(AQ, 3, 1, 2),
    r(AQ, 3, 1, 2),
    r(AQ, 3, 1, 2),
    r(AQ, 3, 1, 2),
    r(AQ, 3, 1, 2),
    ("Ready", 1),
    r(AP, 1, 3, 2),
    ("AdvanceCommitIndex", 3),
    ("Heartbeat", 3, 1),
    ("Ready", 3),
    r(AQ, 3, 1, 2),
    ("Ready", 1),
    r(AQ, 3, 2, 2),
    r(AQ, 3, 2, 2),
    ("Ready", 2),
    ("SendSnapshot", 3, 2, 1),
    ("Ready", 3),
    r(AQ, 3, 2, 2),
    ("ClientRequest", 3),
    ("AppendEntries", 3, 1, 2, 3),
    ("Ready", 3),
    r(AQ, 3, 1, 2),
    r(AQ, 3, 1, 2),
    ("Restart", 1),
    ("StepDownToFollower", 3),
    ("Timeout", 1),
    ("Restart", 2),
    ("Timeout", 3),
    ("RequestVote", 3, 3),
    ("RequestVote", 3, 2),
    ("Ready", 3),
    r(RP, 3, 3, 3),
    r(RQ, 3, 2, 3),
    r(RQ, 3, 2, 3),
    ("Ready", 2),
    r(RP, 2, 3, 3),
    ("BecomeLeader", 3),
    ("AppendEntriesToSelf", 3),
]


def tla(a):
    if a[0] == "recv":
        return f"\\E m \\in DOMAIN messages : m.mtype={a[1]} /\\ m.msource={a[2]} /\\ m.mdest={a[3]} /\\ m.mterm={a[4]} /\\ Receive(m)"
    if a[0] == "AppendEntries":
        return f"AppendEntries({a[1]},{a[2]},<<{a[3]},{a[4]}>>)"
    if a[0] == "ClientRequest":
        return f"ClientRequest({a[1]},0)"
    return f"{a[0]}({','.join(map(str, a[1:]))})"


N = {
    "Timeout": "timeout",
    "RequestVote": "requestVote",
    "Ready": "ready",
    "BecomeLeader": "becomeLeader",
    "ClientRequest": "clientRequest",
    "AppendEntries": "appendEntries",
    "AppendEntriesToSelf": "appendToSelf",
    "AdvanceCommitIndex": "advanceCommit",
    "Heartbeat": "heartbeat",
    "SendSnapshot": "sendSnapshot",
    "Restart": "restart",
    "StepDownToFollower": "stepDown",
}
K = {RQ: 0, RP: 1, AQ: 2, AP: 3}


def lean(a):
    if a[0] == "recv":
        return f"fun s => pick s {K[a[1]]} {a[2] - 1} {a[3] - 1} {a[4]}"
    n = 2 if a[0] in ("RequestVote", "AppendEntries", "Heartbeat", "SendSnapshot") else 1
    return (
        "fun _ => some (."
        + N[a[0]]
        + " "
        + " ".join(str(x - 1) if k < n else str(x) for k, x in enumerate(a[1:]))
        + ")"
    )


FIRST = r"""
Sum(op(_), S) == MapThenSumSet(op, S)
Who(x) == IF x = Nil THEN 0 ELSE x
Bit(b) == IF b THEN 1 ELSE 0
Role(x) == CASE x = Follower -> 0 [] x = Candidate -> 1 [] x = Leader -> 2
"""
LAST = r"""
Post(m) == Body(m) + 19 * m.msource + 23 * m.mdest + 29 * m.mterm
Mail(bag) == Sum(LAMBDA m : bag[m] * Post(m), DOMAIN bag)
Events(E) == Sum(LAMBDA e : 31 * e.server + 37 * e.term + 41 * Entries(e.entries), E)
Histories == 2 * Events(commitHistory) + 3 * Events(electionHistory)
Servers == Sum(LAMBDA i : (2 * i + 1) * One(i), Server)
"""
SUMS = """
def sum (l : List Nat) : Nat := l.foldl (· + ·) 0
def bit (b : Bool) : Nat := if b then 1 else 0
def who (x : Option Server) : Nat := match x with | some j => j + 1 | none => 0
def roleD : Role → Nat | .follower => 0 | .candidate => 1 | .leader => 2
def kindOf : Body → Nat | .voteRequest .. => 0 | .voteResponse .. => 1 | .appendRequest .. => 2 | .appendResponse .. => 3
"""


def counted(module: str, digest: str, script: list, tla, depth: int) -> str:
    cuts = (len(script) + 1) * 10
    cases = " [] ".join(f"pc={k} -> {tla(a)}" for k, a in enumerate(script))
    return f"""---- MODULE Count ----
EXTENDS {module}, TLC, FiniteSetsExt
{FIRST}{digest}
VARIABLES pc, free
ASSUME \\A i \\in 1000..6000 : TLCSet(i,0)
CInit == Init /\\ pc=0 /\\ free=0
Trace == pc<{len(script)} /\\ free=0 /\\ (CASE {cases}) /\\ protocolVars' # protocolVars /\\ RecordEvents /\\ pc'=pc+1 /\\ free'=0
Free == free<{depth} /\\ Next /\\ protocolVars' # protocolVars /\\ free'=free+1 /\\ pc'=pc
CNext == Trace \\/ Free
Seen == LET k==1000+pc*10+free IN TLCSet(k,TLCGet(k)+1) /\\ TLCSet(k+2500,(TLCGet(k+2500)+Digest) % 1000003)
Done == PrintT(<<"LEVELS",[i \\in 1..{2 * cuts} |-> TLCGet(IF i <= {cuts} THEN 999+i ELSE 3499+i-{cuts})]>>)
====
"""


def levels(folder: Path, jars: list[Path], constants: str, cuts: int, depth: int) -> list[list[list[int]]]:
    names = ["Follower", "Candidate", "Leader", "Nil", "ValueEntry", "ConfigEntry", RQ, RP, AQ, AP]
    (folder / "Count.cfg").write_text(
        constants
        + "".join(f"CONSTANT {n}={n}\n" for n in names)
        + "INIT CInit\nNEXT CNext\nINVARIANT Seen\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Done\n"
    )
    c = [int(x) for x in printed(folder, jars)]
    half = len(c) // 2
    return [[[c[k * 10 + at], c[half + k * 10 + at]] for at in range(depth + 1)] for k in range(cuts)]


def printed(folder: Path, jars: list[Path]) -> list[str]:
    command = ["java", "-Xmx12g", "-cp", ":".join(map(str, jars)), "tlc2.TLC", "-workers", "1"]
    command += ["-config", "Count.cfg", "Count.tla"]
    output = subprocess.run(command, cwd=folder, capture_output=True, text=True).stdout
    levels = re.search(r'"LEVELS",\s*<<(.*?)>>', output, re.S)
    if not levels or "Error:" in output:
        sys.exit("TLC\n" + output[output.find("Error:") :][:3000])
    return levels[1].split(",")


def walk(space: str, first: str, depth: int) -> str:
    return f"""def out (l : Nat) (s0 : State) : List (List Nat) := Id.run do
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
end {space}
open {space} in
def main : IO Unit := do
  let mut s := {first}
  let mut states := #[s]
  for f in trace do
    match f s with
    | none => throw (IO.userError s!"no message at {{states.size}}")
    | some a =>
      let t := freeze (step s a)
      if key t == key s then throw (IO.userError s!"disabled at {{states.size}}")
      s := t
      states := states.push s
  let ts := states.map fun s => Task.spawn fun _ => out {depth} s
  for t in ts do IO.println (toString t.get)
"""


def walked(program: str, lean: Path, folder: Path) -> list[list]:
    (folder / "Walk.lean").write_text(program)
    for command in (
        [lean, "-c", "Walk.c", "Walk.lean"],
        [lean.parent / "leanc", "-O2", "-o", "walk", "Walk.c"],
        ["./walk"],
    ):
        ran = subprocess.run(command, cwd=folder, capture_output=True, text=True)
        if ran.returncode:
            sys.exit("Lean\n" + (ran.stdout + ran.stderr)[-3000:])
    return [json.loads(line) for line in ran.stdout.splitlines()]


def compared(run_tlc, run_lean, script: list) -> None:
    parser = argparse.ArgumentParser(description="Compare a Lean model of Raft with TLC.")
    parser.add_argument("tlaps_bench", type=Path, help="a clone of TLAPS-Bench")
    parser.add_argument("tla2tools", type=Path, help="tla2tools.jar")
    parser.add_argument("community", type=Path, help="CommunityModules-deps.jar")
    parser.add_argument("--lean", type=Path, required=True, help="the lean binary of the toolchain")
    parser.add_argument("--depth", type=int, default=2, help="steps to explore after each scripted step")
    arguments = parser.parse_args()
    if not 1 <= arguments.depth <= 9:
        parser.error("the depth is from 1 to 9")
    jars = [arguments.tla2tools.resolve(), arguments.community.resolve()]
    with tempfile.TemporaryDirectory(prefix="formal-raft-tlc-") as scratch, ThreadPoolExecutor(2) as pool:
        folder = Path(scratch)
        tlc = pool.submit(run_tlc, arguments.tlaps_bench.resolve(), jars, arguments.depth, folder)
        lean = pool.submit(run_lean, arguments.lean.resolve(), arguments.depth, folder)
        tlc, lean = tlc.result(), lean.result()
    differ = [at for at in range(len(script) + 1) if tlc[at] != lean[at]]
    for at in differ:
        print(f"after step {at}: TLC {tlc[at]}, Lean {lean[at]}")
    if differ or len(tlc) != len(lean):
        sys.exit(1)
    print(f"{sum(count for walk in lean for count, _ in walk)} states after {len(lean)} cuts of the run, same as TLC")


DIGEST = (
    r"""
Entries(e) == Sum(LAMBDA k : k * (7 * e[k].term + 3 + e[k].value.val), 1..Len(e))
Sort(m) == CASE m.msubtype = "app" -> 0 [] m.msubtype = "heartbeat" -> 1 [] m.msubtype = "snapshot" -> 2
Body(m) == CASE m.mtype = RequestVoteRequest -> 100 + 5 * m.mlastLogTerm + 7 * m.mlastLogIndex
  [] m.mtype = RequestVoteResponse -> 200 + 5 * Bit(m.mvoteGranted)
  [] m.mtype = AppendEntriesRequest -> 300 + 5 * Sort(m) + 7 * m.mprevLogIndex + 11 * m.mprevLogTerm
       + 13 * Entries(m.mentries) + 17 * m.mcommitIndex
  [] m.mtype = AppendEntriesResponse -> 400 + 5 * Sort(m) + 7 * Bit(m.msuccess) + 11 * m.mmatchIndex
Pair(i, j) == matchIndex[i][j] + 3 * Bit(j \in votesResponded[i]) + 5 * Bit(j \in votesGranted[i])
Saved(d) == d.currentTerm + 3 * Who(d.votedFor) + 5 * Entries(d.logEntries) + 7 * d.commitIndex
One(i) == currentTerm[i] + 2 * Who(votedFor[i]) + 3 * Role(state[i]) + 5 * Entries(log[i])
  + 7 * commitIndex[i] + 11 * Saved(durableState[i]) + 43 * Sum(LAMBDA j : (2 * j + 1) * Pair(i, j), Server)
"""
    + LAST
    + "Digest == Mail(messages) + 5 * Mail(pendingMessages) + Histories + Servers"
)


def run_tlc(bench: Path, jars: list[Path], L: int, W: Path) -> list[list[list[int]]]:
    d = W / "tla"
    d.mkdir()
    shutil.copy(bench / "benchmark/proof-from-scratch-module/etcd_raft/etcd_raftModel.tla", d)
    (d / "Count.tla").write_text(counted("etcd_raftModel", DIGEST, T, tla, L))
    return levels(d, jars, "CONSTANT Server={1,2,3}\nCONSTANT InitServer={1,2,3}\n", len(T) + 1, L)


RECORD = """def insert (e : Event) (l : List Event) : List Event := if e ∈ l then l else e :: l
def record (s t : State) : State :=
  { t with
    committed := (List.range 3).foldl (fun l i => if s.commit i < t.commit i then
      insert ⟨i, t.term i, (t.log i).take (t.commit i)⟩ l else l) s.committed
    elected := (List.range 3).foldl (fun l i => if s.role i ≠ .leader ∧ t.role i = .leader then
      insert ⟨i, t.term i, t.log i⟩ l else l) s.elected }

"""


def recorded(model: str) -> str:
    return model[: model.index("def record")] + RECORD + model[model.index("def step ") :]


def small() -> str:
    s = MODEL.read_text().replace("EtcdRaftFull", "EtcdRaftFullSmall")
    a = s.index("abbrev Bag :=")
    b = s.index("structure State")
    s = (
        s[:a]
        + """abbrev Bag := List Message

def count (b : Bag) (m : Message) : Nat := b.count m

def add (m : Message) (b : Bag) : Bag := m :: b

def remove (m : Message) (b : Bag) : Bag := b.erase m

def moved (i : Server) (pending messages : Bag) : Bag :=
  pending.filter (fun x => x.source = i) ++ messages

def cleared (i : Server) (pending : Bag) : Bag := pending.filter fun x => x.source ≠ i

"""
        + s[b:]
    )
    s = s.replace("committed : Event → Bool", "committed : List Event").replace(
        "elected : Event → Bool", "elected : List Event"
    )
    s = s.replace(
        "{ n := 0, messages := fun _ => 0, pending := fun _ => 0", "{ n := 3, messages := [], pending := []"
    ).replace("committed := fun _ => false, elected := fun _ => false", "committed := [], elected := []")
    s = recorded(s)
    a = s.index("def decided")
    return s[:a] + "end EtcdRaftFullSmall\n"


def run_lean(LEAN: Path, L: int, W: Path) -> list[list[list[int]]]:
    prog = (
        "import Std.Data.HashSet\n"
        + small()
        + f"""
namespace EtcdRaftFullSmall
def three : List Nat := [0,1,2]
instance : Inhabited Role := ⟨.follower⟩
instance : Inhabited Durable := ⟨⟨0,none,[],0⟩⟩
def freeze (s : State) : State :=
  let te := (three.map s.term).toArray
  let ro := (three.map s.role).toArray
  let vo := (three.map s.vote).toArray
  let lo := (three.map s.log).toArray
  let co := (three.map s.commit).toArray
  let du := (three.map s.durable).toArray
  let re := (three.flatMap fun i => three.map (s.responded i)).toArray
  let gr := (three.flatMap fun i => three.map (s.granted i)).toArray
  let ma := (three.flatMap fun i => three.map (s.matched i)).toArray
  {{ s with
    term := fun i => te[i]!
    role := fun i => ro[i]!
    vote := fun i => vo[i]!
    log := fun i => lo[i]!
    commit := fun i => co[i]!
    durable := fun i => du[i]!
    responded := fun i j => re[3 * i + j]!
    granted := fun i j => gr[3 * i + j]!
    matched := fun i j => ma[3 * i + j]! }}
def bag (b : Bag) : List String := (b.map fun m => (repr m).pretty 100000).mergeSort (· ≤ ·)
def key (s : State) : String := (repr (bag s.messages, bag s.pending, three.map s.term, three.map s.role, three.map s.vote, three.map s.log, three.map s.commit, three.map (fun i => (three.map (s.responded i), three.map (s.granted i), three.map (s.matched i))), three.map s.durable, (s.committed.map fun e => (repr e).pretty 100000).mergeSort (· ≤ ·), (s.elected.map fun e => (repr e).pretty 100000).mergeSort (· ≤ ·))).pretty 100000
{SUMS}
def entriesD (l : List Entry) : Nat := sum ((List.range l.length).map fun k => match (l[k]? : Option Entry) with
  | some e => (k + 1) * (7 * e.term + 3 + e.value) | none => 0)
def sortD : Kind → Nat | .app => 0 | .heartbeat => 1 | .snapshot => 2
def bodyD : Body → Nat
  | .voteRequest t i => 100 + 5 * t + 7 * i
  | .voteResponse g => 200 + 5 * bit g
  | .appendRequest k p pt e c => 300 + 5 * sortD k + 7 * p + 11 * pt + 13 * entriesD e + 17 * c
  | .appendResponse k ok i => 400 + 5 * sortD k + 7 * bit ok + 11 * i
def mailD (b : Bag) : Nat := sum (b.map fun m => bodyD m.body + 19 * (m.source + 1) + 23 * (m.dest + 1) + 29 * m.term)
def eventsD (l : List Event) : Nat := sum (l.map fun e => 31 * (e.server + 1) + 37 * e.term + 41 * entriesD e.entries)
def digest (s : State) : Nat :=
  mailD s.messages + 5 * mailD s.pending + 2 * eventsD s.committed + 3 * eventsD s.elected + sum (three.map fun i => (2 * i + 3) * (
    s.term i + 2 * who (s.vote i) + 3 * roleD (s.role i) + 5 * entriesD (s.log i) + 7 * s.commit i +
    11 * ((s.durable i).term + 3 * who (s.durable i).vote + 5 * entriesD (s.durable i).log + 7 * (s.durable i).commit) +
    43 * sum (three.map fun j => (2 * j + 3) * (s.matched i j + 3 * bit (s.responded i j) + 5 * bit (s.granted i j)))))
def pick (s : State) (k a b t : Nat) : Option Action :=
  (s.messages.find? fun m => kindOf m.body = k ∧ m.source = a ∧ m.dest = b ∧ m.term = t).map .receive
def actions (s : State) : List Action :=
  (three.flatMap fun i => [.restart i, .timeout i, .becomeLeader i, .clientRequest i, .advanceCommit i, .appendToSelf i, .ready i, .stepDown i] ++
    three.flatMap fun j => [.requestVote i j, .heartbeat i j] ++ (List.range (s.commit i + 1)).map (.sendSnapshot i j) ++
      (List.range ((s.log i).length + 2)).flatMap fun a => (List.range ((s.log i).length + 2)).map (.appendEntries i j a)) ++
  s.messages.eraseDups.flatMap fun m => [.receive m, .duplicate m, .drop m]
def trace : List (State → Option Action) := [{", ".join(map(lean, T))}]
"""
        + walk("EtcdRaftFullSmall", "init", L)
    )
    return walked(prog, LEAN, W)


if __name__ == "__main__":
    compared(run_tlc, run_lean, T)
