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


def printed(folder: Path, jars: list[Path]) -> list[str]:
    command = ["java", "-Xmx12g", "-cp", ":".join(map(str, jars)), "tlc2.TLC", "-workers", "1"]
    command += ["-config", "Count.cfg", "Count.tla"]
    output = subprocess.run(command, cwd=folder, capture_output=True, text=True).stdout
    levels = re.search(r'"LEVELS",\s*<<(.*?)>>', output, re.S)
    if not levels or "Error:" in output:
        sys.exit("TLC\n" + output[-3000:])
    return levels[1].split(",")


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


def compared(run_tlc, run_lean, script: list, size) -> None:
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
    print(f"{sum(map(size, lean))} states after {len(lean)} cuts of the run, same as TLC")


def run_tlc(bench: Path, jars: list[Path], L: int, W: Path) -> list[list[int]]:
    d = W / "tla"
    d.mkdir()
    shutil.copy(bench / "benchmark/proof-from-scratch-module/etcd_raft/etcd_raftModel.tla", d)
    cases = " [] ".join(f"pc={k} -> {tla(a)}" for k, a in enumerate(T))
    (d / "Count.tla").write_text(f"""---- MODULE Count ----
EXTENDS etcd_raftModel
VARIABLES pc, free
ASSUME \\A i \\in 1000..2000 : TLCSet(i,0)
CInit == Init /\\ pc=0 /\\ free=0
Trace == pc<{len(T)} /\\ free=0 /\\ (CASE {cases}) /\\ protocolVars' # protocolVars /\\ RecordEvents /\\ pc'=pc+1 /\\ free'=0
Free == free<{L} /\\ Next /\\ protocolVars' # protocolVars /\\ free'=free+1 /\\ pc'=pc
CNext == Trace \\/ Free
Seen == LET k==1000+pc*10+free IN TLCSet(k,TLCGet(k)+1)
Done == PrintT(<<"LEVELS",[i \\in 1..{(len(T) + 1) * 10} |-> TLCGet(999+i)]>>)
====
""")
    names = ["Follower", "Candidate", "Leader", "Nil", "ValueEntry", "ConfigEntry", RQ, RP, AQ, AP]
    (d / "Count.cfg").write_text(
        "CONSTANT Server={1,2,3}\nCONSTANT InitServer={1,2,3}\n"
        + "".join(f"CONSTANT {n}={n}\n" for n in names)
        + "INIT CInit\nNEXT CNext\nINVARIANT Seen\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Done\n"
    )
    c = [int(x) for x in printed(d, jars)]
    return [c[k * 10 : k * 10 + L + 1] for k in range(len(T) + 1)]


def small():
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
    a = s.index("def decided")
    return s[:a] + "end EtcdRaftFullSmall\n"


def run_lean(LEAN: Path, L: int, W: Path) -> list[list[int]]:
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
def kindOf : Body → Nat | .voteRequest .. => 0 | .voteResponse .. => 1 | .appendRequest .. => 2 | .appendResponse .. => 3
def pick (s : State) (k a b t : Nat) : Option Action :=
  (s.messages.find? fun m => kindOf m.body = k ∧ m.source = a ∧ m.dest = b ∧ m.term = t).map .receive
def actions (s : State) : List Action :=
  (three.flatMap fun i => [.restart i, .timeout i, .becomeLeader i, .clientRequest i, .advanceCommit i, .appendToSelf i, .ready i, .stepDown i] ++
    three.flatMap fun j => [.requestVote i j, .heartbeat i j] ++ (List.range (s.commit i + 1)).map (.sendSnapshot i j) ++
      (List.range ((s.log i).length + 2)).flatMap fun a => (List.range ((s.log i).length + 2)).map (.appendEntries i j a)) ++
  s.messages.eraseDups.flatMap fun m => [.receive m, .duplicate m, .drop m]
def trace : List (State → Option Action) := [{", ".join(map(lean, T))}]
def out (l : Nat) (s0 : State) : List Nat := Id.run do
  let mut front := #[s0]
  let mut r := [1]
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
    r := r ++ [next.size]
  return r
end EtcdRaftFullSmall
open EtcdRaftFullSmall in
def main : IO Unit := do
  let mut s := init
  let mut states := #[s]
  for f in trace do
    match f s with
    | none => throw (IO.userError s!"no message at {{states.size}}")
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
    compared(run_tlc, run_lean, T, sum)
