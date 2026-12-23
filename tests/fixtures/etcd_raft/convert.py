import json
import sys

ROLES = {"StateFollower": "follower", "StateCandidate": "candidate", "StateLeader": "leader"}


class Trace:
    def __init__(self, voters, size):
        self.size = size
        start = {"voters": voters} if size is None else {"voters": voters, "size": size}
        self.steps = [{"action": {"start": start}}]
        self.len, self.commit, self.decided = {}, {}, {}
        self.votes, self.acks, self.asked, self.wanted = {}, {}, {}, {}

    def add(self, name, **fields):
        self.steps.append({"action": {name: fields}})

    def read(self, event):
        node, name, message = int(event["nid"]), event["name"], event.get("msg")
        term, leads = event["state"]["term"], event["role"] == "StateLeader"
        record = {"term": [[node, term]], "vote": [[node, int(event["state"]["vote"])]]}
        if event["role"] in ROLES:
            record["role"] = [[node, ROLES[event["role"]]]]
        if self.size is not None:
            record |= {"len": [[node, event["log"]]], "commit": [[node, event["state"]["commit"]]]}
            if leads and name != "BecomeLeader":
                self.propose(node, event["log"])
            self.replicate(node, name, message, event["log"])
        if name == "BecomeCandidate":
            self.add("campaign", n=node)
        elif name == "BecomeFollower":
            self.add("follow", n=node, t=term)
        elif name == "ReceiveRequestVoteRequest":
            self.wanted[node, int(message["from"]), message["term"]] = message
        elif name == "SendRequestVoteResponse" and not message["reject"]:
            to = int(message["to"])
            wanted = self.wanted.get((node, to, message["term"]))
            if to != node and wanted is None:
                sys.exit(f"{node} votes for {to} in term {message['term']} without a request")
            self.add("grant", v=node, c=to, t=message["term"])
            del record["vote"]
            record["granted"] = [[node, [[to, [[message["term"], True]]]]]]
            if wanted:
                self.holds(to, wanted)
        elif name == "ReceiveRequestVoteResponse" and not message["reject"]:
            votes = self.votes.setdefault((node, message["term"]), [])
            if int(message["from"]) not in votes:
                votes.append(int(message["from"]))
        elif name == "BecomeLeader":
            self.add("lead", n=node, q=list(self.votes.get((node, term), [])))
        if self.size is not None:
            self.advance(node, term, leads, event["state"]["commit"])
        self.check(record)

    def propose(self, node, size):
        for _ in range(self.len.get(node, self.size), size):
            self.add("propose", n=node)
            self.len[node] = size

    def replicate(self, node, name, message, size):
        if name == "ReceiveAppendEntriesRequest":
            self.asked[node] = message
        if not message or message["type"] != "MsgAppResp" or message["reject"]:
            return
        term, upto = message["term"], message["index"]
        if name == "SendAppendEntriesResponse":
            asked = self.asked.get(node, {"type": None, "term": None, "entries": 0, "index": 0})
            kind, sent = asked["type"], asked["index"] + asked["entries"]
            if upto == 0:
                return
            if int(message["to"]) == node:
                prev = upto
            elif kind == "MsgApp" and asked["term"] == term and sent == upto:
                prev = asked["index"]
            elif kind == "MsgSnap" and asked["term"] == term and asked["entries"] == upto:
                prev = self.commit.get(node, self.size)
            else:
                sys.exit(f"{node} acknowledges {upto} in term {term} after the request {asked}")
            self.add("accept", n=node, t=term, prev=prev, upto=upto)
            self.steps[-1]["state"] = {"acked": [[node, [[term, [[upto, True]]]]]]}
            if kind == "MsgApp" and int(message["to"]) != node:
                self.holds(node, asked)
            self.len[node] = size
        elif name == "ReceiveAppendEntriesResponse":
            acks, sender = self.acks.setdefault((node, term), {}), int(message["from"])
            acks[sender] = max(acks.get(sender, 0), upto)

    def holds(self, node, message):
        if self.size is not None and message["index"] > self.size:
            log = [[node, [[message["index"], message["logTerm"]]]]]
            self.steps[-1].setdefault("state", {})["log"] = log

    def advance(self, node, term, leads, commit):
        if commit <= self.commit.get(node, self.size):
            return
        self.commit[node] = commit
        if leads:
            acks = self.acks.get((node, term), {})
            self.add("decide", n=node, upto=commit, q=[v for v, k in acks.items() if k >= commit])
            self.decided[commit] = term
        else:
            chosen = min((k for k in self.decided if k >= commit), default=0)
            self.add("learn", n=node, upto=commit, t=self.decided.get(chosen, 0), k=chosen)

    def check(self, record):
        state = self.steps[-1].setdefault("state", {})
        for field, pairs in record.items():
            known = dict(map(tuple, state.get(field, [])))
            for key, value in pairs:
                if known.setdefault(key, value) != value:
                    sys.exit(f"{field} of {key} changes without an event: {known[key]} to {value}")
            state[field] = [list(pair) for pair in known.items()]


def convert(path, logs):
    events = [json.loads(line) for line in open(path)]
    configs = {tuple(event["conf"][0]) for event in events if event["conf"][0]}
    if len(configs) != 1 or any(event["conf"][1] for event in events):
        return "the cluster changes"
    sizes = {event["log"] for event in events if event["name"] == "InitState"}
    if logs and len(sizes) != 1:
        return "the nodes start with different logs"
    trace = Trace([int(voter) for voter in configs.pop()], sizes.pop() if logs else None)
    for event in events:
        if not logs or event["name"] not in ("InitState", "ApplyConfChange"):
            trace.read(event)
    return trace.steps


model, target, *paths = sys.argv[1:]
traces, names = [], []
for path in paths:
    name = path.split("/")[-1].removesuffix(".txt.ndjson")
    steps = convert(path, {"election": False, "log": True}[model])
    if isinstance(steps, str):
        print(f"left out, {steps}:", name)
        continue
    traces.append(steps)
    names.append(name)
with open(target, "w") as out:
    json.dump(traces, out)
print(len(traces), "traces,", sum(map(len, traces)), "steps:", ", ".join(names))
