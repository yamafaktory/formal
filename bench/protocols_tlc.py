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
from dataclasses import dataclass
from pathlib import Path

BENCH = Path(__file__).resolve().parent
TEMPORAL = BENCH.parent / "rust" / "formal-core" / "lean" / "Temporal.lean"
P4, P3, P2 = (f"(List.finRange {n})" for n in (4, 3, 2))
ENUMERATIONS = ("RmState", "TmState", "CacheState", "Request", "Reply", "Thread", "Loc", "Location")

PROVERS = """---- MODULE TLAPS ----
SMT == TRUE
SMTT(limit) == TRUE
Zenon == TRUE
ZenonT(limit) == TRUE
IsaM(method) == TRUE
PTL == TRUE
====
"""


@dataclass(frozen=True)
class Instance:
    folder: str
    module: str
    constants: str
    invariants: tuple[str, ...]
    key: str
    definitions: str = ""
    init: str = "Init"
    next: str = "Next"
    starts_apart: bool = False
    levels: int | None = None
    freeze: str = "def freeze (s : State) : State := s"
    model: str | None = None


def hash_table(size: int, fps: list[int], limit: int) -> Instance:
    return Instance(
        "OpenAddressing", "OpenAddressing",
        f"CONSTANT K = {size}\nCONSTANT fps = {{{','.join(map(str, fps))}}}\nCONSTANT empty = Empty\nCONSTANT Writer = {{1,2}}\n"
        f"CONSTANT Reader = {{}}\nCONSTANT L = {limit}",
        ("CompleteAsSafety", "Consistent", "Contains", "Duplicates", "Sorted"),
        f"s.started, {list(range(1, size + 1))}.map s.table, s.external, s.newexternal, s.evict, s.waitCnt, {fps}.map s.history, "
        "[0, 1].map (fun p => ((s.pc p).toNat, (s.stack p).map (fun f => (f.ei, f.ej, f.lo)), s.ei p, s.ej p, "
        "s.lo p, s.fp p, s.index p, s.result p, s.expected p))",
        starts_apart=True,
        freeze=f"""def Action.samples : List Action :=
  .start ⟨{size}, {fps}, {min(fps)}, {max(fps)}, 2, 0, {limit}⟩ :: [0, 1].flatMap fun p =>
    [.finish p, .put p, .waitEv p, .endWEv p, .chkSnc p, .cntns p, .onSnc p, .insrt p, .isMth p, .cas p,
      .tryEv p, .waitIns p, .endEv p, .strIns p, .nestedIns p, .set p, .flush p, .rtrn p] ++
    {fps}.map (.pick p)
def freeze (s : State) : State :=
  let table' := ((List.range {size + 1}).map fun i => s.table (Int.ofNat i)).toArray
  let history' := ((List.range {max(fps) + 1}).map fun f => s.history (Int.ofNat f)).toArray
  let pc' := ([0, 1].map s.pc).toArray
  let stack' := ([0, 1].map s.stack).toArray
  let ei' := ([0, 1].map s.ei).toArray
  let ej' := ([0, 1].map s.ej).toArray
  let lo' := ([0, 1].map s.lo).toArray
  let fp' := ([0, 1].map s.fp).toArray
  let index' := ([0, 1].map s.index).toArray
  let result' := ([0, 1].map s.result).toArray
  let expected' := ([0, 1].map s.expected).toArray
  {{ s with
    table := fun i => table'[i.toNat]?.getD none
    history := fun f => history'[f.toNat]?.getD false
    pc := fun p => pc'[p]?.getD .done
    stack := fun p => stack'[p]?.getD []
    ei := fun p => ei'[p]?.getD 0
    ej := fun p => ej'[p]?.getD 0
    lo := fun p => lo'[p]?.getD none
    fp := fun p => fp'[p]?.getD 0
    index := fun p => index'[p]?.getD 0
    result := fun p => result'[p]?.getD false
    expected := fun p => expected'[p]?.getD none }}""",
        model="OpenAddressing",
    )


INSTANCES = {
    "TwoThreadMutex": Instance(
        "two_thread_mutex", "two_thread_mutex", "", (),
        "s.lock, (s.threads 0).toNat, (s.threads 1).toNat",
    ),
    "ReadersWriters": Instance(
        "tlaplus_examples_ReadersWriters", "ReadersWriters", "CONSTANT NumActors = 3",
        ("TypeOK", "Safety"),
        f"{P3}.map s.readers, {P3}.map s.writers, s.waiting.map fun p => (decide (p.1 = .read), p.2)",
    ),
    "SimpleAllocator": Instance(
        "tlaplus_examples_allocator", "SimpleAllocator",
        "CONSTANT Clients = {c1,c2,c3}\nCONSTANT Resources = {r1,r2}",
        ("TypeInvariant", "ResourceMutex"),
        f"{P3}.flatMap (fun c => {P2}.map (s.unsat c)), {P3}.flatMap (fun c => {P2}.map (s.alloc c))",
    ),
    "Ewd840": Instance(
        "tlaplus_examples_ewd840", "EWD840", "CONSTANT N = 3", ("TypeOK", "TerminationDetection"),
        f"s.n, {P3}.map s.active, {P3}.map s.black, s.tpos, s.tblack", starts_apart=True,
    ),
    "CigaretteSmokers": Instance(
        "tlaplus_examples_CigaretteSmokers", "CigaretteSmokers",
        "CONSTANT m = m\nCONSTANT p = p\nCONSTANT t = t\n"
        "CONSTANT Ingredients <- AllIngredients\nCONSTANT Offers <- AllOffers",
        ("TypeOK", "AtMostOne"),
        f"s.started, {P3}.map s.dealer, {P3}.map s.smoking",
        definitions="CONSTANTS m, p, t\nAllIngredients == {m,p,t}\nAllOffers == {{m,p},{m,t},{p,t}}",
        starts_apart=True,
    ),
    "LamportMutex": Instance(
        "tlaplus_examples_lamport_mutex", "LamportMutex", "CONSTANT N = 3\nCONSTANT maxClock = 100",
        ("Mutex", "BoundedNetwork"),
        f"{P3}.map s.clock, {P3}.flatMap (fun p => {P3}.map (s.req p)), "
        f"{P3}.flatMap (fun p => {P3}.map (s.ack p)), "
        f"{P3}.flatMap (fun p => {P3}.map fun q => (s.network p q).map "
        f"fun | .req c => c + 2 | .ack => 0 | .rel => 1), {P3}.map s.crit",
        levels=12,
    ),
    "TwoPhase": Instance(
        "tlaplus_examples_transaction_commit", "TwoPhase", "CONSTANT RM = {r1,r2,r3}",
        ("TPTypeOK", "Consistent"),
        f"{P3}.map (fun r => (s.rmState r).toNat), s.tmState.toNat, {P3}.map s.tmPrepared, "
        f"{P3}.map s.preparedSent, s.commitSent, s.abortSent",
        definitions="Consistent == TC!TCConsistent", init="TPInit", next="TPNext",
    ),
    "GermanData": Instance(
        "tlaplus_examples_GermanProtocol", "GermanData",
        "CONSTANT NODE = {n1,n2}\nCONSTANT DATA = {d1,d2}\nCONSTANT NoData = nd\nCONSTANT NoNode = nn",
        ("TypeOK", "DataProp", "TransactionConsistency", "DirectoryAccurate", "ExclusiveIsolation",
         "WritebackCarriesLatest"),
        f"s.started, {P2}.map (fun i => ((s.cache i).toNat, s.cacheData i, (s.chan1 i).toNat, "
        "(s.chan2 i).toNat, s.chan2Data i, s.invAck i, s.chan3Data i, s.invSet i, s.shrSet i)), "
        "s.exGntd, s.curCmd.toNat, s.curPtr, s.memData, s.auxData",
        starts_apart=True,
    ),
    "Bosco": Instance(
        "tlaplus_examples_bosco", "bosco", "CONSTANT N = 4\nCONSTANT T = 1\nCONSTANT F = 1",
        ("TypeOK", "Lemma3_0", "Lemma3_1", "Lemma4_0", "Lemma4_1"),
        f"s.n, {P4}.map (fun p => (s.pc p).toNat), "
        f"{P4}.flatMap (fun p => {P4}.flatMap fun q => [s.rcvd p q false, s.rcvd p q true]), "
        f"{P4}.flatMap (fun q => [s.sent q false, s.sent q true])",
        starts_apart=True, levels=3,
        freeze=f"""def freeze (s : State) : State :=
  let pc := ({P4}.map s.pc).toArray
  let rc := ({P4}.flatMap fun p => {P4}.flatMap fun q => [s.rcvd p q false, s.rcvd p q true]).toArray
  let se := ({P4}.flatMap fun q => [s.sent q false, s.sent q true]).toArray
  {{ s with
    pc := fun p => pc[p.val]?.getD .v0
    rcvd := fun p q m => rc[8 * p.val + 2 * q.val + m.toNat]?.getD false
    sent := fun q m => se[2 * q.val + m.toNat]?.getD false }}""",
    ),
    "Sailfish": Instance(
        "tlaplus_examples_dag-consensus", "Sailfish",
        "CONSTANT N = {1,2,3,4}\nCONSTANT F = {4}\nCONSTANT R <- Rounds\nCONSTANT IsQuorum <- Quorum\n"
        "CONSTANT IsBlocking <- Blocking\nCONSTANT Leader <- Leads\nCONSTANT GST = 2",
        ("TypeOK", "Agreement", "Liveness"),
        "(List.range 17).map fun i => s.vs (vertex i), "
        "(List.range 17).flatMap (fun i => (List.range 17).map fun j => s.es (vertex i) (vertex j)), "
        f"{P4}.map s.round, {P4}.map s.log",
        definitions="Rounds == 1..3\nQuorum(q) == Cardinality(q) >= 3\nBlocking(q) == Cardinality(q) >= 2\n"
        "Leads(r) == ((r-1) % 4) + 1",
        freeze=f"""def place : Vertex → Nat
  | none => 0
  | some (p, r) => 1 + p.val + 4 * r
def vertex (i : Nat) : Vertex := if i = 0 then none else some (node ((i - 1) % 4), (i - 1) / 4)
def freeze (s : State) : State :=
  let v := ((List.range 17).map fun i => s.vs (vertex i)).toArray
  let e := ((List.range 17).flatMap fun i => (List.range 17).map fun j => s.es (vertex i) (vertex j)).toArray
  let r := ({P4}.map s.round).toArray
  let l := ({P4}.map s.log).toArray
  {{ s with
    vs := fun a => v[place a]?.getD false
    es := fun a b => if place a < 17 ∧ place b < 17 then e[17 * place a + place b]?.getD false else false
    round := fun p => r[p.val]?.getD 0
    log := fun p => l[p.val]?.getD [] }}""",
    ),
    "IvyTlb": Instance(
        "ivy_examples_tlb", "ivy_examples_tlb",
        "CONSTANT Processor = {1,2}\nCONSTANT PMap = {1,2}\nCONSTANT PageEntry = {1,2}", ("NoError",),
        f"s.started, {P2}.map (fun p => ((s.pc p).toNat, s.userpmap p, s.writepmap p, s.actionlock p, "
        "s.actionneeded p, s.active p, s.interrupt p, s.currentcpu p, s.plock p, s.tlb p, s.pentry p)), "
        f"{P2}.flatMap (fun p => {P2}.map fun q => decide (q ∈ s.todo p)), s.error",
        definitions="Start == Init /\\ userpmap = [p \\in Processor |-> 1] /\\ writepmap = userpmap"
        " /\\ currentcpu = userpmap /\\ tlb = userpmap /\\ pentry = [m \\in PMap |-> 1]",
        init="Start", starts_apart=True,
        freeze=f"""def freeze (s : State) : State :=
  let pc' := ({P2}.map s.pc).toArray
  let userpmap' := ({P2}.map s.userpmap).toArray
  let writepmap' := ({P2}.map s.writepmap).toArray
  let actionlock' := ({P2}.map s.actionlock).toArray
  let actionneeded' := ({P2}.map s.actionneeded).toArray
  let active' := ({P2}.map s.active).toArray
  let interrupt' := ({P2}.map s.interrupt).toArray
  let currentcpu' := ({P2}.map s.currentcpu).toArray
  let plock' := ({P2}.map s.plock).toArray
  let tlb' := ({P2}.map s.tlb).toArray
  let pentry' := ({P2}.map s.pentry).toArray
  let todo' := ({P2}.map s.todo).toArray
  {{ s with
    pc := fun i => pc'[i.val]?.getD .boot
    userpmap := fun i => userpmap'[i.val]?.getD 0
    writepmap := fun i => writepmap'[i.val]?.getD 0
    actionlock := fun i => actionlock'[i.val]?.getD false
    actionneeded := fun i => actionneeded'[i.val]?.getD false
    active := fun i => active'[i.val]?.getD false
    interrupt := fun i => interrupt'[i.val]?.getD false
    currentcpu := fun i => currentcpu'[i.val]?.getD 0
    plock := fun i => plock'[i.val]?.getD false
    tlb := fun i => tlb'[i.val]?.getD 0
    pentry := fun i => pentry'[i.val]?.getD 0
    todo := fun i => todo'[i.val]?.getD [] }}""",
    ),
    "OpenAddressing": hash_table(2, [1, 2, 3], 1),
    "OpenAddressingWrapped": hash_table(4, [1, 2, 3, 5], 2),
    "OpenAddressingApart": hash_table(4, [1, 2, 3], 2),
    "SimpleMutex": Instance(
        "SimpleMutex", "SimpleMutex", "", ("MutualExclusion",),
        f"{P2}.map fun p => (s.trying p, (s.pc p).toNat)",
    ),
    "Peterson": Instance(
        "Peterson", "Peterson", "", ("MutualExclusion",),
        f"{P2}.map (fun p => (s.flag p, (s.pc p).toNat)), s.turn",
    ),
    "Ticket": Instance(
        "ivy_examples_ticket", "ivy_examples_ticket", "CONSTANT Thread = {t1,t2,t3}\nCONSTANT Nat <- Tickets", ("MutualExclusion",),
        "s.n, [0, 1, 2].map fun t => ((s.pc t).toNat, s.m t), s.service, s.nextTicket",
        definitions="Tickets == 0..20", starts_apart=True, levels=12,
        freeze="""def Action.samples : List Action :=
  .start 3 :: [0, 1, 2].flatMap fun t => [.take t, .enter t, .leave t]
def freeze (s : State) : State :=
  let pc' := ([0, 1, 2].map s.pc).toArray
  let m' := ([0, 1, 2].map s.m).toArray
  { s with pc := fun t => pc'[t]?.getD .idle, m := fun t => m'[t]?.getD 0 }""",
    ),
    "TicketNested": Instance(
        "ivy_examples_ticket_nested", "ivy_examples_ticket_nested", "CONSTANT Thread = {t1,t2,t3}\nCONSTANT Nat <- Tickets", ("MutualExclusion",),
        "s.n, [0, 1, 2].map fun t => ((s.pc t).toNat, s.m t, s.c t), s.service, s.nextTicket",
        definitions="Tickets == 0..20", starts_apart=True, levels=12,
        freeze="""def Action.samples : List Action :=
  .start 3 :: [0, 1, 2].flatMap fun t => [.take t, .enter t, .nested t, .leave t]
def freeze (s : State) : State :=
  let pc' := ([0, 1, 2].map s.pc).toArray
  let m' := ([0, 1, 2].map s.m).toArray
  let c' := ([0, 1, 2].map s.c).toArray
  { s with pc := fun t => pc'[t]?.getD .idle, m := fun t => m'[t]?.getD 0, c := fun t => c'[t]?.getD 0 }""",
    ),
    "AlternatingBit": Instance(
        "ivy_examples_alternating_bit_protocol", "ivy_examples_alternating_bit_protocol",
        "CONSTANT Value = {v1,v2,bot}\nCONSTANT Bot = bot\nCONSTANT Nat <- Places", (),
        "(List.range 9).map s.senderArray, (List.range 9).map s.receiverArray, s.senderI, s.senderGenI, s.receiverI, "
        "s.senderBit, s.receiverBit, s.dataChan.map (fun m => (m.value, m.bit)), s.ackChan",
        definitions="Places == 0..8", levels=8,
        freeze="""def Action.samples : List Action :=
  [.generate 0, .generate 1, .sendData, .receiveAck, .receiveData, .sendAck] ++
    (List.range 9).flatMap fun i => [.dropData i, .dropAck i]
def freeze (s : State) : State :=
  let sender := ((List.range 9).map s.senderArray).toArray
  let receiver := ((List.range 9).map s.receiverArray).toArray
  { s with senderArray := fun i => sender[i]?.getD none, receiverArray := fun i => receiver[i]?.getD none }""",
    ),
    "BlockingQueue": Instance(
        "tlaplus_examples_BlockingQueue", "BlockingQueue",
        "CONSTANT Producers = {p1,p2}\nCONSTANT Consumers = {c1,c2,c3}\nCONSTANT BufCapacity = 2", ("TypeInv",),
        "s.producers, s.buffer, [0, 1].map s.waitingProducer, [0, 1, 2].map s.waitingConsumer",
        starts_apart=True,
        freeze="""def Action.samples : List Action :=
  .start 2 3 2 :: ([0, 1].flatMap fun p => [0, 1, 2].map (.put p)) ++ [0, 1, 2].flatMap fun c => [0, 1].map (.get c)
def freeze (s : State) : State :=
  let producers := ([0, 1].map s.waitingProducer).toArray
  let consumers := ([0, 1, 2].map s.waitingConsumer).toArray
  { s with
    waitingProducer := fun p => producers[p]?.getD false
    waitingConsumer := fun c => consumers[c]?.getD false }""",
    ),
    "AtomicBakery": Instance(
        "AtomicBakery", "AtomicBakery", "CONSTANT N = 2", ("MutualExclusion",),
        "s.n, [0, 1].map fun p => (s.num p, s.flag p, (s.pc p).toNat, [0, 1].map (s.unread p), s.max p, s.nxt p)",
        definitions="Start == num = [i \\in P |-> 0] /\\ flag = [i \\in P |-> FALSE] /\\ unread = [i \\in P |-> {}]"
        " /\\ max = num /\\ nxt = [i \\in P |-> 1] /\\ pc = [i \\in P |-> \"p1\"]",
        init="Start", starts_apart=True, levels=40,
        freeze="""def Action.samples : List Action :=
  .start 2 :: [0, 1].flatMap fun p =>
    [.choose p, .readAll p, .number p, .chosen p, .enter p, .compare p, .leave p, .reset p] ++
    [0, 1].flatMap fun i => [.read p i, .pick p i]
def freeze (s : State) : State :=
  let num' := ([0, 1].map s.num).toArray
  let flag' := ([0, 1].map s.flag).toArray
  let pc' := ([0, 1].map s.pc).toArray
  let unread' := ([0, 1].map fun p => ([0, 1].map (s.unread p)).toArray).toArray
  let max' := ([0, 1].map s.max).toArray
  let nxt' := ([0, 1].map s.nxt).toArray
  { s with
    num := fun p => num'[p]?.getD 0
    flag := fun p => flag'[p]?.getD false
    pc := fun p => pc'[p]?.getD .p1
    unread := fun p i => (unread'[p]?.bind (·[i]?)).getD false
    max := fun p => max'[p]?.getD 0
    nxt := fun p => nxt'[p]?.getD 0 }""",
    ),
}


def tlc_levels(name: str, source: Path, jar: Path, scratch: Path) -> list[int]:
    instance = INSTANCES[name]
    folder = scratch / name
    shutil.copytree(source / "source" / instance.folder, folder)
    (folder / "TLAPS.tla").write_text(PROVERS)
    bound = f'Bound == TLCGet("level") <= {instance.levels}' if instance.levels else ""
    (folder / "Count.tla").write_text(f"""---- MODULE Count ----
EXTENDS {instance.module}, TLC, Integers, Sequences
{instance.definitions}
{bound}
ASSUME \\A i \\in 101..400 : TLCSet(i, 0)
Seen == TLCSet(100 + TLCGet("level"), TLCGet(100 + TLCGet("level")) + 1)
Done == PrintT(<<"LEVELS", [i \\in 1..300 |-> TLCGet(100 + i)]>>)
====
""")
    lines = [instance.constants, f"INIT {instance.init}", f"NEXT {instance.next}", "INVARIANT Seen"]
    lines += [f"INVARIANT {invariant}" for invariant in instance.invariants]
    lines += ["CONSTRAINT Bound"] if instance.levels else []
    (folder / "Count.cfg").write_text("\n".join([*lines, "CHECK_DEADLOCK FALSE", "POSTCONDITION Done"]) + "\n")
    output = subprocess.run(
        ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", "-config", "Count.cfg", "Count.tla"],
        cwd=folder, capture_output=True, text=True,
    ).stdout
    found = re.search(r'"LEVELS",\s*<<(.*?)>>', output, re.DOTALL)
    if found is None or "Error:" in output:
        sys.exit(f"{name}: TLC failed\n{output[-2000:]}")
    counts = [int(count) for count in found[1].split(",")]
    while counts and counts[-1] == 0:
        counts.pop()
    return counts[: instance.levels]


def numbered(source: str) -> str:
    lines = []
    for name in ENUMERATIONS:
        if found := re.search(rf"inductive {name} where\n((?:  \| \w+\n)+)", source):
            lines.append(f"def {name}.toNat : {name} → Nat")
            lines += [f"  | .{value} => {at}" for at, value in enumerate(re.findall(r"\| (\w+)", found[1]))]
    return "\n".join(lines)


def lean_levels(name: str, lean: Path, scratch: Path) -> list[int]:
    instance = INSTANCES[name]
    model = instance.model or name
    small = BENCH / "protocols" / f"{model}Small.lean"
    path = small if small.exists() else BENCH / "protocols" / f"{model}.lean"
    source = path.read_text()
    if "import Formal.Temporal\n" in source:
        source = TEMPORAL.read_text() + source.replace("import Formal.Temporal\n", "")
    levels = (instance.levels or 300) + instance.starts_apart
    program = scratch / f"{name}.lean"
    program.write_text(f"""import Std.Data.HashSet
{source}
namespace {path.stem}
{numbered(source)}
{instance.freeze}
def key (s : State) := ({instance.key})
partial def walk (left : Nat) (seen : Std.HashSet String) (front : Array State) (out : Array Nat) :
    Array Nat := Id.run do
  if front.isEmpty || left == 0 then return out
  if left == 1 then return out.push front.size
  let mut seen := seen
  let mut next := #[]
  for s in front do
    for a in Action.samples do
      let t := freeze (step s a)
      let k := reprStr (key t)
      if !seen.contains k then
        seen := seen.insert k
        next := next.push t
  walk (left - 1) seen next (out.push front.size)
end {path.stem}
open {path.stem} in
def main : IO Unit :=
  IO.println (walk {levels} (Std.HashSet.emptyWithCapacity.insert (reprStr (key init))) #[init] #[]).toList
""")
    binary = scratch / f"{name}-walk"
    subprocess.run([lean, "-c", f"{binary}.c", program.name], cwd=scratch, check=True)
    subprocess.run([lean.parent / "leanc", "-O2", "-o", binary, f"{binary}.c"], check=True)
    counts = json.loads(subprocess.run([binary], check=True, capture_output=True, text=True).stdout)
    return counts[instance.starts_apart :]


def main() -> None:
    parser = argparse.ArgumentParser(description="Compare the states of each level with TLC.")
    parser.add_argument("tlaps_bench", type=Path, help="a clone of TLAPS-Bench")
    parser.add_argument("tla2tools", type=Path, help="tla2tools.jar")
    parser.add_argument("--lean", type=Path, required=True, help="the lean binary of the toolchain")
    parser.add_argument("--only", nargs="+", choices=INSTANCES, default=list(INSTANCES))
    arguments = parser.parse_args()
    differ = []
    with tempfile.TemporaryDirectory(prefix="formal-tlc-") as folder:
        scratch = Path(folder)
        for name in arguments.only:
            tlc = tlc_levels(name, arguments.tlaps_bench.resolve(), arguments.tla2tools.resolve(), scratch)
            lean = lean_levels(name, arguments.lean.resolve(), scratch)
            same = tlc == lean
            print(f"{name}: {sum(lean)} states on {len(lean)} levels, {'same as TLC' if same else f'TLC {tlc}, Lean {lean}'}", flush=True)
            differ += [] if same else [name]
    if differ:
        sys.exit(1)


if __name__ == "__main__":
    main()
