# Two models of etcd's Raft and its traces

`EtcdElection.lean` is a model of leader election in [etcd-io/raft](https://github.com/etcd-io/raft),
a Raft library in Go. `traces.json` holds 17 traces, recorded from the scenarios that the library
tests itself with. formal proves the four properties of the model for a cluster of any size, and
the model allows each trace.

`EtcdRaft.lean` adds log replication. Its one property, `safe`, states two facts for a cluster of any
size. At any moment, no two leaders share a term, and no two nodes disagree on an entry that both
committed. An entry is only the term of the leader that made it.
`proofs/EtcdRaft/safe.always.lean` proves it. An agent wrote that proof, and formal checks it.
formal alone proves the property for runs of one action.
`log_traces.json` holds 15 traces, and the model allows them all. They record the length of each log,
each commit index, each acknowledged entry, and the term of the entry before each append.

This says nothing about the library beyond those runs. The proofs cover the models.

| File | Content |
|---|---|
| `EtcdElection.lean` | the model, by hand |
| `trace_record_test.go` | the one file to add to the library, a test that records its trace events |
| `convert.py` | turns the recorded events into the traces formal reads, for either model |
| `traces.json` | 17 traces, 356 steps |
| `wrong.json` | six copies of a real trace, each with one planted mistake |
| `EtcdRaft.lean` | the model with log replication, by hand |
| `proofs/` | the proof of `EtcdRaft.lean`, 1,786 lines |
| `log_traces.json` | 15 traces, 889 steps |
| `log_wrong.json` | eight traces that start as a real one and end at one planted mistake |
| `events/` | the events of one scenario, for `test_convert.py` |
| `test_convert.py` | tests that `convert.py` stops when no request explains an answer |

## What the traces changed in the model
A new leader can send a commit index that an earlier leader decided. The first version of
`EtcdRaft.lean` allowed a follower to commit only what a leader decided in the current term. One trace
departed there, so the model changed and the proof with it.

`log_wrong.json` plants these mistakes, and formal rejects each at its step:
- a leader commits without a majority
- a follower commits an entry before any leader decides it
- a node loses an entry that it acknowledged
- an append leaves a gap in a log
- a node votes for a candidate with a shorter log
- a leader commits an entry of an earlier term because a majority stores it
- a node acknowledges an entry that its log lacks
- an entry has the term of no leader

## What the election model leaves out
- Log replication and the check of a candidate's log.
- The pre vote. Three of the recorded scenarios use it. `convert.py` leaves out the role
  `StatePreCandidate`, so nothing checks that role.
- The leader a node knows. The library grants no vote to a new candidate while a node knows one. The
  model allows that vote.
- A vote that a node refuses. `convert.py` makes no action from it.
- A change of the cluster. 11 of the 28 scenarios change it, and `convert.py` leaves them out.
- The library reports a vote before it stores it. So the step of a vote records no `vote`, and the
  next event of that node does. The step records the vote in `granted` instead.

The library validates traces of these events itself, against its own TLA+ model:
https://github.com/etcd-io/raft/tree/main/tla

## What the log model leaves out
- The content of an entry. An entry is the term of the leader that made it.
- Messages. A node reads the log of a leader directly, so the model allows an append at any time.
  A follower may also commit before a leader tells it to.
- The commit index inside a request. `convert.py` does not read it.
- The terms of the entries that every node starts with. The model gives them term 0.
- The pre vote, the leader a node knows and a change of the cluster, as above.
- A restart and the disk. A step stores its state at once.
- A snapshot as such. `convert.py` turns it into an append from the commit index.
- Two scenarios whose nodes start with different logs.
- A refused append, and the answer with index 0 to a leader of an earlier term. `convert.py` makes no
  action from either.

## Record the traces again
The library is at commit `2acdff9d79e3242acdf7ed1e9a556e1f7f5024e8`.

```sh
git clone https://github.com/etcd-io/raft && cd raft
git checkout 2acdff9d79e3242acdf7ed1e9a556e1f7f5024e8
cp <formal>/tests/fixtures/etcd_raft/trace_record_test.go .
mkdir events
TRACE_DIR=$PWD/events go test -tags with_tla -run TestRecordTraces .
python3 <formal>/tests/fixtures/etcd_raft/convert.py election traces.json events/*.ndjson
python3 <formal>/tests/fixtures/etcd_raft/convert.py log log_traces.json events/*.ndjson
cd <formal>/tests/fixtures/etcd_raft
formal check EtcdElection.lean --trace <raft>/traces.json
formal check EtcdRaft.lean --trace <raft>/log_traces.json
```

## Sources
- Diego Ongaro and John Ousterhout, "In Search of an Understandable Consensus Algorithm",
  USENIX ATC 2014. It has no arXiv version:
  https://www.usenix.org/conference/atc14/technical-sessions/presentation/ongaro
- Heidi Howard, Chris Jensen, Amaury Chamayou and Edward Ashton, "Lean Mean Tracing Machines:
  Continuous Validation of the Confidential Consortium Framework",
  https://arxiv.org/abs/2612.24719
- Qian Cheng et al., "Specular: Push-Button Model Checking of Real-World Systems",
  https://arxiv.org/abs/2607.25333
