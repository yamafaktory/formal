import slean


def test_the_summary_takes_the_median_and_reports_another_output():
    lean = [(1.0, 0.5, "a"), (9.0, 4.0, "a"), (2.0, 0.6, "a")]
    row, same = slean.summary("ring", {"lean": lean, "slean": [(3.0, 6.0, "a")]})
    assert row == "| `ring` | 2.0 s | 3.0 s | +50% | 0.6 GB | 6.0 GB | yes |"
    assert same
    row, same = slean.summary("ring", {"lean": lean, "slean": [(3.0, 6.0, "b")]})
    assert row.endswith("| no |")
    assert not same


def test_the_differences_name_the_run_and_the_line():
    lean = [(1.0, 0.5, "same\nholds\n"), (1.0, 0.5, "same\nholds\n")]
    slean_runs = [(1.0, 0.5, "same\nopen\n")]
    text = slean.differences("ring", {"lean": lean, "slean": slean_runs})
    assert "+++ ring on slean, run 1" in text
    assert "ring on lean, run 2" not in text
    assert "-holds\n+open\n" in text
