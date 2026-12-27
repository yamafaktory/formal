import proofs

ENTRY = {
    "model": "bench/held_out/Small.lean",
    "seconds": 8,
    "alone": 54,
    "properties": {"Small.q": "agent", "Small.r": "formal", "Small.s": "open"},
}


def test_a_verdict_says_who_wrote_the_proof():
    assert proofs.state("✓", "proved by formal's own tactics") == "formal"
    assert proofs.state("✓", "proved") == "agent"
    assert proofs.state("✗", "refuted by a run") == "refuted"
    assert proofs.state("·", "no proof yet") == "open"


def test_each_row_gives_the_time_of_the_check_it_names():
    alone, agent = proofs.rows([ENTRY], {("held_out", "Small"): "a small lock"})
    assert "`r`" in alone and alone.endswith("| **formal** alone | 54 s |")
    assert "`q`" in agent and agent.endswith("| 8 s |")


def test_a_model_without_an_agent_proof_has_one_time():
    entry = {"model": ENTRY["model"], "seconds": 8, "properties": {"Small.r": "formal"}}
    assert proofs.rows([entry], {("held_out", "Small"): "a small lock"})[0].endswith("| 8 s |")


def test_an_open_property_is_listed_as_not_proved():
    assert proofs.left([ENTRY]) == ["| [`Small`](../bench/held_out/Small.lean) | `s` | open |"]
