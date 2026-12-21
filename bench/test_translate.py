import json
import subprocess
import sys

import pytest

import translate

SPEC = """namespace Small

/-- code: vendor/small.py small -/
def small (input : Int × Int) : Bool := input.1 < input.2

def small.valid (input : Int × Int) : Bool := input.2 != 0

def small.inputs : List (Int × Int) := [(1, 2)]

def p : Prop := small (1, 2) = true

end Small
"""

TASK = translate.Task.read("py-small", "Spec.lean", SPEC)


def test_a_task_reads_its_code_and_its_function_from_the_spec():
    assert TASK == translate.Task(
        id="py-small",
        spec="Spec.lean",
        namespace="Small",
        file="small.py",
        function="small",
        short="small",
        input="Int × Int",
        output="Bool",
    )
    assert (TASK.lean, TASK.language) == ("Small.small", "python")


def test_every_second_model_names_the_code_of_its_spec_in_a_namespace_of_its_own():
    for task in translate.tasks():
        second = translate.model(task.id, "Second.lean")
        assert (second.file, second.function, second.input, second.output) == (
            task.file, task.function, task.input, task.output,
        )
        assert second.namespace != task.namespace


@pytest.mark.parametrize(
    ("id", "given", "expected"),
    [
        ("py-leapdays", [[2000, 2024]], [6]),
        ("py-median-low", [[4, 1, 3, 2]], [2]),
        ("ts-range", [[0, [5, 2]]], [[0, 2, 4]]),
        ("ts-pad", [["😀", 4]], [" 😀 "]),
        ("rs-mod-floor", [[-7, 2]], [1]),
        ("go-add64", [[18446744073709551615, [1, 0]], [2, [3, 1]]], [[0, 1], [6, 0]]),
    ],
)
def test_the_code_answers_on_the_inputs_formal_writes(tmp_path, id, given, expected):
    task = translate.model(id)
    (tmp_path / "inputs.json").write_text(json.dumps({task.lean: given}))
    translate.answer(task, tmp_path, tmp_path / "inputs.json", tmp_path / "answers.json")
    assert json.loads((tmp_path / "answers.json").read_text()) == {task.lean: expected}


def test_an_unknown_task_is_refused():
    done = subprocess.run(
        [sys.executable, str(translate.BENCH / "translate.py"), "check", "--only", "py-leapday"],
        capture_output=True,
        text=True,
    )
    assert (done.returncode, done.stderr.strip()) == (1, "no such task: py-leapday")


def seed(find="input.1 < input.2", replace="input.1 ≤ input.2"):
    return translate.Seed(task="py-small", name="s", kind="comparison", find=find, replace=replace, witness="(2, 2)")


def test_a_seed_replaces_its_text_once():
    assert "input.1 ≤ input.2" in translate.seeded(SPEC, seed())


@pytest.mark.parametrize("find", ["absent", "input"])
def test_a_seed_that_does_not_match_exactly_once_is_refused(find):
    with pytest.raises(ValueError):
        translate.seeded(SPEC, seed(find=find))


def test_every_seed_applies_to_its_task_s_spec():
    tasks = {task.id: task for task in translate.tasks()}
    for planted in translate.seeds():
        text = (translate.MODELS / planted.task / "Spec.lean").read_text()
        translate.witnessed(translate.seeded(text, planted), tasks[planted.task], planted.witness)


def test_the_probes_draw_like_the_function_without_its_answers():
    probed = translate.probes(SPEC, TASK)
    assert probed.endswith(
        "/-- code: vendor/none/missing small -/\n"
        "def formal_probe_bare (input : Int × Int) : Bool := default\n"
        "def formal_probe_bare.inputs := small.inputs\n"
        "/-- code: vendor/none/missing small -/\n"
        "def formal_probe_bounded (input : Int × Int) : Bool := default\n"
        "def formal_probe_bounded.inputs := small.inputs\n"
        "def formal_probe_bounded.valid := small.valid\n"
        "/-- code: vendor/small.py small -/\n"
        "def formal_probe_seeded (input : Int × Int) : Bool := default\n"
        "def formal_probe_seeded.inputs := small.inputs\n"
        "def formal_probe_seeded.valid := small.valid\n"
        "/-- code: vendor/none/missing small -/\n"
        "def formal_probe_listed (input : Int × Int) : Bool := default\n"
        "def formal_probe_listed.inputs := small.inputs\n"
        "def formal_probe_listed.valid (input : Int × Int) : Bool := "
        "(small.inputs).contains input && small.valid input\n\nend Small\n"
    )


def test_a_witness_goes_first_in_the_listed_inputs():
    assert "def small.inputs : List (Int × Int) := [(2, 2), (1, 2)]" in translate.witnessed(SPEC, TASK, "(2, 2)")


def test_the_first_difference_reads_back_as_json():
    output = '✓ Small.p  cached\n✗ Small.small  differs from vendor/small.py small at ["a: spec", 3]: spec 1, code 2\n'
    assert translate.difference(output, "Small.small") == ["a: spec", 3]
    assert translate.difference("✓ Small.small  matches vendor/small.py small\n", "Small.small") is None


def test_advice_is_each_indented_line_under_the_function():
    output = "✓ Small.small  matches small.py small\n  inputs too few: x\n  a second model\n0 of 1 properties hold\n"
    assert translate.advice(output, "Small.small") == ["inputs too few: x", "a second model"]


def test_the_spec_without_examples_lists_no_input():
    assert "def small.inputs : List (Int × Int) := []\n" in translate.emptied(SPEC, TASK)


@pytest.mark.parametrize(
    ("found", "caught"),
    [([0, 0], "drawn"), ([-9, 0], "bounds"), ([59, 60], "constants"), ([700, 3], "separation"), ([9, 9], "second"), (None, "missed")],
)
def test_a_caught_bug_counts_for_the_first_step_whose_inputs_hold_it(found, caught):
    sets = {
        "drawn": [[1, 2], [0, 0]],
        "bounds": [[1, 2], [0, 0], [-9, 0]],
        "constants": [[1, 2], [0, 0], [-9, 0], [59, 60]],
        "separation": [[1, 2], [0, 0], [-9, 0], [59, 60], [700, 3]],
        "second": [[1, 2], [0, 0], [-9, 0], [59, 60], [700, 3], [9, 9]],
    }
    assert translate.step(found, sets) == caught


def test_the_report_counts_each_step_and_names_what_each_kind_missed(tmp_path):
    records = [
        {"task": "a", "seed": "none", "kind": None, "step": "missed", "examples": False, "matched": True, "seconds": 2.0, "second_seconds": 1.0, "formal": "formal 3.3.0"},
        {"task": "a", "seed": "x", "kind": "division", "step": "drawn", "examples": True, "matched": False, "seconds": 2.0, "second_seconds": 1.0, "formal": "formal 3.3.0"},
        {"task": "a", "seed": "y", "kind": "overflow", "step": "missed", "examples": False, "matched": True, "seconds": 2.0, "second_seconds": 1.0, "formal": "formal 3.3.0"},
    ]
    (tmp_path / "records.jsonl").write_text("".join(json.dumps(record) + "\n" for record in records))
    report = translate.report(tmp_path)
    assert "| edges and draws | 1 | 50% |" in report
    assert "| no input | 1 | 50% |" in report
    assert "| overflow | 1 | a y |" in report
    assert "The spec's own examples alone catch 1 of the 2." in report
    assert "Correct models that do not match their code: none." in report
    assert "on a cold cache: 2.0 s alone, 1.0 s with `--second`." in report
    assert "Measured with formal 3.3.0." in report


def test_the_report_keeps_the_last_record_of_each_bug(tmp_path):
    record = {"task": "a", "kind": "division", "matched": False, "seconds": 1.0, "second_seconds": 1.0, "formal": "f"}
    lines = [
        {**record, "seed": "x", "step": "missed", "examples": False},
        {**record, "seed": "x", "step": "drawn", "examples": False},
    ]
    (tmp_path / "records.jsonl").write_text("".join(json.dumps(line) + "\n" for line in lines))
    report = translate.report(tmp_path)
    assert report.startswith("1 planted bugs over 1 functions")
    assert "| edges and draws | 1 | 100% |" in report
