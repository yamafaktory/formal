import json, sys

ROLES = {"StateFollower": "follower", "StateCandidate": "candidate", "StateLeader": "leader"}


def convert(path):
    events = [json.loads(line) for line in open(path)]
    configs = {tuple(e["conf"][0]) for e in events if e["conf"][0]}
    if len(configs) != 1 or any(e["conf"][1] for e in events):
        return None
    voters = [int(v) for v in configs.pop()]
    steps = [{"action": {"start": {"voters": voters}}}]
    received = {}
    for e in events:
        node, state = int(e["nid"]), e["state"]
        term, vote, message = state["term"], int(state["vote"]), e.get("msg")
        record = {"term": [[node, term]], "vote": [[node, vote]]}
        if e["role"] in ROLES:
            record["role"] = [[node, ROLES[e["role"]]]]
        action = None
        if e["name"] == "BecomeCandidate":
            action = {"campaign": {"n": node}}
        elif e["name"] == "BecomeFollower":
            action = {"follow": {"n": node, "t": term}}
        elif e["name"] == "SendRequestVoteResponse" and not message["reject"]:
            to = int(message["to"])
            action = {"grant": {"v": node, "c": to, "t": message["term"]}}
            del record["vote"]
        elif e["name"] == "ReceiveRequestVoteResponse" and not message["reject"]:
            votes = received.setdefault((node, message["term"]), [])
            if int(message["from"]) not in votes:
                votes.append(int(message["from"]))
        elif e["name"] == "BecomeLeader":
            action = {"lead": {"n": node, "q": list(received.get((node, term), []))}}
        if action:
            steps.append({"action": action, "state": record})
        else:
            steps[-1].setdefault("checks", []).append(record)
    return steps


def merged(steps):
    for step in steps:
        state = step.pop("state", {})
        for check in step.pop("checks", []):
            for field, pairs in check.items():
                for key, value in pairs:
                    known = dict(map(tuple, state.get(field, [])))
                    if known.get(key, value) != value:
                        raise ValueError(f"{field} of {key} changes without an event: {known[key]} to {value}")
                    state[field] = [[k, v] for k, v in {**known, key: value}.items()]
        if state:
            step["state"] = state
    return steps


traces, names = [], []
for path in sys.argv[2:]:
    steps = convert(path)
    name = path.split("/")[-1].removesuffix(".txt.ndjson")
    if steps is None:
        print("left out, the cluster changes:", name)
        continue
    try:
        traces.append(merged(steps))
        names.append(name)
    except ValueError as error:
        print(name, error)
json.dump(traces, open(sys.argv[1], "w"))
print(len(traces), "traces,", sum(map(len, traces)), "steps:", ", ".join(names))
