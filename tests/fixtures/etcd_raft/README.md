# Traces of etcd's leader election

`EtcdElection.lean` is a model of leader election in [etcd-io/raft](https://github.com/etcd-io/raft),
a Raft library in Go. `traces.json` holds 17 traces, recorded from the scenarios that the library
tests itself with. formal proves the four properties of the model for a cluster of any size, and
the model allows each trace.

This says nothing about the library beyond those 17 runs. The proof covers the model.

| File | Content |
|---|---|
| `EtcdElection.lean` | the model, by hand |
| `trace_record_test.go` | the one file to add to the library, a test that records its trace events |
| `convert.py` | turns the recorded events into the traces formal reads |
| `traces.json` | 17 traces, 356 steps |
| `wrong.json` | six copies of a real trace, each with one planted mistake |

## What the model leaves out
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

## Record the traces again
The library is at commit `2acdff9d79e3242acdf7ed1e9a556e1f7f5024e8`.

```sh
git clone https://github.com/etcd-io/raft && cd raft
git checkout 2acdff9d79e3242acdf7ed1e9a556e1f7f5024e8
cp <formal>/tests/fixtures/etcd_raft/trace_record_test.go .
mkdir events
TRACE_DIR=$PWD/events go test -tags with_tla -run TestRecordTraces .
python3 <formal>/tests/fixtures/etcd_raft/convert.py traces.json events/*.ndjson
formal check <formal>/tests/fixtures/etcd_raft/EtcdElection.lean --trace $PWD/traces.json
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
