import argparse
import json

import bench
import protocols
import pytest


def ended(result, error=False, seconds=60.0, timed_out=False):
    line = json.dumps({"type": "result", "is_error": error, "result": result}) + "\n"
    return bench.Outcome(line, None if timed_out else int(error), timed_out, seconds), ""


@pytest.fixture
def attend(monkeypatch, tmp_path):
    monkeypatch.setattr(protocols, "RESULTS", tmp_path / "results")
    monkeypatch.setattr(bench, "agent_sandbox", lambda run, arm: [])
    slept = []
    monkeypatch.setattr(protocols.time, "sleep", slept.append)

    def run(answers, still_open):
        asked = []
        answers, still_open = iter(answers), iter(still_open)

        def agent(argv, work, limit):
            asked.append((argv[2], argv[3], limit))
            home = tmp_path / "agent" / "home" / ".claude" / "projects"
            home.mkdir(parents=True, exist_ok=True)
            (home / f"{argv[4]}.jsonl").touch()
            return next(answers)

        monkeypatch.setattr(bench, "agent", agent)
        monkeypatch.setattr(protocols, "checked", lambda folder, name: ([], next(still_open), 0.0))
        options = argparse.Namespace(minutes=10, model="m", effort=None)
        parts = protocols.attended("TwoThreadMutex", "prove it", tmp_path, options)
        return asked, len(parts), slept

    return run


def test_an_agent_that_stops_early_goes_on_in_the_same_session(attend):
    asked, parts, slept = attend([ended("done"), ended("done")], [["M.p"], []])
    assert parts == 2 and slept == []
    assert asked[0] == ("prove it", "--session-id", 600.0)
    assert asked[1][1:] == ("--resume", 540.0) and "M.p" in asked[1][0]


def test_a_usage_limit_is_waited_out_and_the_wait_costs_no_agent_time(attend):
    asked, parts, slept = attend([ended("You've hit your limit", error=True), ended("done")], [[]])
    assert parts == 2 and slept == [protocols.PAUSE]
    assert asked[1] == ("Go on.", "--resume", 540.0)


def test_any_other_error_ends_the_run(attend):
    _, parts, slept = attend([ended("the model does not exist", error=True)], [])
    assert parts == 1 and slept == []


def test_a_run_ends_at_its_time(attend):
    _, parts, _ = attend([ended("", seconds=600.0, timed_out=True)], [])
    assert parts == 1
