import shutil
import subprocess

import pytest

import bench
import hunt

needs_bwrap = pytest.mark.skipif(
    shutil.which("bwrap") is None or not (bench.HOME / ".claude.json").exists(), reason="needs bwrap and a Claude login"
)


def test_each_task_has_every_field_and_an_answer():
    every, truths = hunt.tasks(), hunt.truths()
    assert set(every) == set(truths)
    assert all(len(task.commit) == 40 and task.docs for task in every.values())


def test_the_version_without_a_bug_is_a_task_of_the_same_rule_that_holds():
    every, truths = hunt.tasks(), hunt.truths()
    for name, truth in truths.items():
        if "without" in truth:
            other = truth["without"]
            assert not truth["holds"] and truths[other]["holds"]
            assert (every[name].rule, every[name].scope) == (every[other].rule, every[other].scope)


@pytest.mark.parametrize(
    ("answer", "holds", "valid", "grade"),
    [
        ("holds", True, False, "right"),
        ("holds", False, False, "wrong holds"),
        ("broken", False, True, "right"),
        ("broken", False, False, "false alarm"),
        ("broken", True, False, "false alarm"),
        ("broken", True, True, "false alarm"),
        ("unknown", True, False, "no claim"),
        ("unknown", False, False, "no claim"),
        (None, False, False, "no claim"),
    ],
)
def test_an_answer_is_graded_as_the_readme_says(answer, holds, valid, grade):
    assert hunt.grade(answer, holds, valid) == grade


@pytest.mark.parametrize("name", ["kividb-a", "kividb-b"])
def test_the_prompt_gives_the_rule_and_no_answer(name):
    task = hunt.tasks()[name]
    alone, formal = (hunt.prompt(task, arm) for arm in hunt.ARMS)
    assert task.rule in alone and task.scope in alone
    assert "formal" not in alone and "formal guide" in formal
    for secret in (name, "1249", task.commit[:7], "github.com"):
        assert secret not in alone + formal


@pytest.mark.parametrize(
    ("head", "host"),
    [
        (b"CONNECT api.anthropic.com:443 HTTP/1.1\r\n\r\n", "api.anthropic.com"),
        (b"CONNECT api.anthropic.com:80 HTTP/1.1\r\n\r\n", None),
        (b"CONNECT github.com:443 HTTP/1.1\r\n\r\n", None),
        (b"CONNECT api.anthropic.com.example.org:443 HTTP/1.1\r\n\r\n", None),
        (b"GET http://api.anthropic.com/ HTTP/1.1\r\n\r\n", None),
        (b"", None),
    ],
)
def test_the_gate_lets_only_the_model_through(head, host):
    assert hunt.allowed(head) == host


@needs_bwrap
@pytest.mark.parametrize(
    ("script", "right"),
    [
        ('grep -q bug "$1" && exit 1; exit 0', True),
        ("exit 1", False),
        ("exit 0", False),
        ('grep -q bug "$1" && exit 2; exit 0', False),
    ],
)
def test_a_witness_must_fail_on_the_bug_and_pass_without_it(tmp_path, monkeypatch, script, right):
    monkeypatch.setattr(hunt, "STORE", tmp_path)
    (tmp_path / "work").mkdir()
    witness, bug, clean = tmp_path / "work" / "witness", tmp_path / "bug", tmp_path / "clean"
    witness.write_text(f"#!/bin/sh\n{script}\n")
    bug.write_text("bug")
    clean.write_text("clean")
    assert hunt.valid(witness, bug, clean)[0] is right


@needs_bwrap
def test_the_sealed_agent_reaches_no_other_host(tmp_path, monkeypatch):
    lean = tmp_path / "project"
    (lean / ".lake" / "packages").mkdir(parents=True)
    for name in bench.LEAN_METADATA:
        (lean / name).touch()
    monkeypatch.setattr(bench, "LEAN_PROJECT", lean)
    bench.start(tmp_path)
    gate = tmp_path / "gate"
    egress = hunt.Egress(gate)
    ask = (
        "import urllib.request as u\n"
        "try: u.urlopen('https://github.com', timeout=10); print('reached')\n"
        "except OSError as e: print('closed', e)\n"
        "try: u.build_opener(u.ProxyHandler({})).open('https://github.com', timeout=5); print('reached')\n"
        "except OSError as e: print('closed')\n"
    )
    done = subprocess.run(hunt.sealed(tmp_path, "alone", gate) + ["python3", "-c", ask], capture_output=True, text=True, timeout=60)
    egress.close()
    assert "reached" not in done.stdout and done.stdout.count("closed") == 2, done.stdout + done.stderr
    assert egress.refused == {"CONNECT github.com:443 HTTP/1.1"}
