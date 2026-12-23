import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).parent
EVENTS = [json.loads(line) for line in open(HERE / "events/campaign.txt.ndjson")]
CAMPAIGN = 2


class Convert(unittest.TestCase):
    def convert(self, model, events):
        with tempfile.TemporaryDirectory() as folder:
            source, target = Path(folder, "campaign.txt.ndjson"), Path(folder, "traces.json")
            source.write_text("\n".join(map(json.dumps, events)))
            command = [sys.executable, HERE / "convert.py", model, target, source]
            ran = subprocess.run(command, capture_output=True, text=True)
            return json.loads(target.read_text()) if ran.returncode == 0 else ran.stderr

    def test_it_writes_the_recorded_traces(self):
        for model, name in ("election", "traces.json"), ("log", "log_traces.json"):
            recorded = json.loads((HERE / name).read_text())
            self.assertEqual(self.convert(model, EVENTS), [recorded[CAMPAIGN]])

    def test_an_append_without_entries_explains_no_growth(self):
        empty = [
            event | {"msg": event["msg"] | {"entries": 0}}
            if event["name"] == "ReceiveAppendEntriesRequest"
            else event
            for event in EVENTS
        ]
        self.assertIn("2 acknowledges 3 in term 1 after", self.convert("log", empty))

    def test_an_acknowledgement_needs_an_append(self):
        unsent = [event for event in EVENTS if event["name"] != "ReceiveAppendEntriesRequest"]
        self.assertIn("2 acknowledges 3 in term 1 after", self.convert("log", unsent))

    def test_a_vote_needs_a_request(self):
        unasked = [event for event in EVENTS if event["name"] != "ReceiveRequestVoteRequest"]
        for model in ("election", "log"):
            self.assertIn("2 votes for 1 in term 1", self.convert(model, unasked))


if __name__ == "__main__":
    unittest.main()
