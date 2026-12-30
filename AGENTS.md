# formal

## Rust

The workspace is `rust/`, in five crates:

- `formal-code` — what formal reads from the code a spec describes, through tree-sitter: each
  function, the functions of the same file it names, its constants and a digest. One query per
  language in `formal-code/queries/`, held to the samples in `tests/fixtures/code/`.
- `formal-core` — what can be held to a fixture: the cache key, the spec file,
  the hint table, the guide. No files, no Lean, no requests.
- `formal-lean` — where Lean is, how it is confined, and how it is run.
- `formal-service` — what formal does with a proof: screen, check, remember.
- `formal-server` / `formal-cli` — the HTTP surface, and the binary named `formal`.

A large topic gets a folder with one file for each part of it. `docs/layout.md` holds the rules for these files.

After every change, from `rust/`:

```sh
cargo fmt --all
cargo clippy --all-targets
cargo test
```

Edition 2024, `clippy::pedantic` denied, lint table in the workspace manifest.
`rustfmt.toml` uses nightly-only options, so formatting needs a nightly rustfmt.

The Lean files formal ships keep to 100 columns and end no line in a space:
the modules in `rust/formal-lean/lean/` and `rust/formal-core/lean/`, `spec/`, `proofs/`
and `lean_project/Warmup.lean`. `scripts/check-lean-format.sh` checks it in the `fmt` job.
The fixtures under `tests/` stay out, because recorded outputs pin their text. Any edit to
`FormalAudit.lean` or `FormalCheck.lean` changes the digest the cache stamps, and any edit to
`Temporal.lean` moves the keys of the specs that import it. Any edit to `FormalWalk.lean`
moves the keys of every walk. So keep their lines short when you first write them. Then no
edit for the format alone moves the cache later.

`formal-lean::env::Env` is where configuration comes from. Read it from there
rather than calling `std::env::var`: setting a variable in a live process is
unsafe in Rust 2024, and every constructor already takes a `resolve(&Env)`.

`formal_core::pystr` exists because the frozen fixtures were recorded from
Python. Its idea of whitespace and of a line boundary is the specification for
anything the cache key touches — reaching for `str::lines` or
`char::is_whitespace` instead is how the keys move. A key of a Lean spec
follows Lean's blanks instead (`lean_text::key_text`): Lean reads a tab, a form feed or a
Unicode space as text, so dropping one would keep a key that must move.

## The files that judge changes

Six things decide whether a change is allowed to land. All are data, and none of
them mention an implementation.

- `tests/conformance/golden/responses.json` — the HTTP surface. 42 steps, status
  codes everywhere including the refusals, bodies where formal writes them.
  Driven by `formal-server/tests/conformance.rs`, which can also judge an
  already-running server:

  ```sh
  FORMAL_CONFORMANCE_URL=http://127.0.0.1:1337 cargo test -p formal-server --test conformance
  ```

  Re-record only deliberately, and read the diff — a line moving in that file is
  a decision, not a detail.

- `tests/fixtures/cache_keys.toml` — the exact digests. Get these wrong and every
  cached proof is silently unreachable: the answers stay correct, they just cost
  a Lean run each, forever.

- `tests/fixtures/hint_corpus.toml` — every hint pinned to its text, and every
  rule in the table reached by a sample.

- `tests/fixtures/drawn/` — the inputs formal draws for one type of each kind. A test fails when
  formal no longer draws one of them, and a new one passes. Record them again only on purpose, and
  read which ones go:

  ```sh
  FORMAL_RECORD_DRAWN=1 cargo test -p formal-lean --test lean each_recorded_input
  ```

- `tests/fixtures/check/` — what `formal check` prints. Each case is a spec with a
  wrong proof, a wrong model, a false property or a missing proof, and its output is
  recorded from a real Lean run. `budget.toml` holds the bytes of all the outputs
  together, and the test fails unless they match. A shorter answer lowers it. Raise it
  only with a reason, because an agent pays for every byte.

- `rust/formal-core/guidance/` — the text formal serves. Its four topic bodies
  are pinned by digest inside `responses.json`, so an edit there moves a golden
  entry and has to be re-recorded on purpose.

## The agent skill

`skills/formal/SKILL.md` is the one text that teaches an agent to use formal, for any
agent that reads the Agent Skills format. `formal guide` prints it, and the binary embeds
it. `formal-cli/tests/budget.rs` holds its spec to `tests/fixtures/check/ring_omega/` and
checks its example with Lean. Keep it neutral: name no agent in it. Check it with
`gh skill publish --dry-run .`.

## Hints

The advice for a failing proof lives in `rust/formal-core/guidance/hints.toml`,
not in Rust. `hints.rs` is only the matcher. When adding a rule:

- Order is the semantics — a general rule placed above a specific one swallows it.
- Add a sample to `tests/fixtures/hint_corpus.toml` that reaches it. A rule with
  no sample fails `every_rule_answers_at_least_one_sample`, which is the only
  thing standing between the table and a rule nobody can ever trigger.
- A rule marked `spec = true` answers only a spec that Lean rejects: `rejection` adds
  its hint to the refusal, and a failed proof never gets it. Its corpus samples say
  `spec = true` too. A refusal that no such rule claims gets no hint.

Lean words a tactic failure differently from tactic to tactic and from version to
version. `[handler.tactic_failed] patterns` lists the wordings it recognises, and
the first match names the tactic. A wording missing from that list sends the
failure to the generic fallback without any test failing. When Lean rewords a
failure, add the new wording there, and record the corpus sample from a real Lean
run, never from memory.

## Specs

A Lean spec says what code must do. `spec/` holds one spec per module of formal's
code, named after it: `spec/Pystr.lean` for `formal_core::pystr`,
`spec/ProofCache.lean` for `formal_core::proof_cache`, and so on. Each
`def <name> : Prop :=` in a spec is a property, and its proof is
`proofs/<Namespace>/<name>.lean`, which declares `theorem <Namespace>.<name>.holds`.

Each document below explains one part, and says what must stay true there. Read it before you change that part,
and keep it up to date in the same pull request.

| Document | Read it before you change |
|---|---|
| `docs/checking.md` | how a spec is read, the cache keys, the screen, the second check, the recovery, the lock, `formal check --draft`, or the warm Leans and lanes (`run/`, `verifier/`, `checker/`, `warm.rs`) |
| `docs/code.md` | the `formal-code` crate or a new language, the inputs formal draws, `formal check --run` and its sandbox filter (`filter.rs`), a second model or the mutants |
| `docs/model.md` | `formal model`, the engine in `formal-code/src/model/`, or the tables in `formal-code/languages/` |
| `docs/machines.md` | the walk (`FormalWalk.lean`), the traces or the machine formal adds to a spec |
| `docs/temporal.md` | `Formal.Temporal`, liveness, reachability, stable properties or the ranks |
| `docs/invariants.md` | induction, the tactics (`FormalGround.lean`), the learner (`FormalLearn*.lean`) or the memory of the tactics |
| `docs/search.md` | the search (`FormalSearch.lean`), or the generators and the decisions it adds |

The README stays short: what formal is, how to start, one example and the main results. The reference for users is in
`docs/guide/`, one page for each topic. Put a new detail there, and not in the README.

These rules hold for each Lean module that formal ships:

- A module on Lean's path never holds an axiom. The audit trusts each imported module, so a proof could reach it.
- The name of a new command starts with `#formal_`, so that the screen refuses it in a proof.
- `FormalCheck` declares no keyword but its two commands, because every check imports it.
- An edit to `FormalMutate.lean` moves the keys of the answers.

## Lean

The tests that need Lean do nothing when there is none, so `cargo test` is safe
without it and much slower with it. `formal setup --mathlib` installs what they need:
plain `formal setup` installs Lean and Plausible only, and the tests that import Mathlib
then fail. These tests are the only thing that says formal still checks proofs:

```sh
cargo test -p formal-lean --test lean          # a true theorem, a false one, a hole, a batch
cargo test -p formal-lean --test audit         # the false theorems Lean accepts and formal must not
cargo test -p formal-lean --test warm          # a warm Lean gives the verdict a cold one gives
cargo test -p formal-lean --test confinement   # the sandbox confines what it claims to
cargo test -p formal-lean --test guide_lemmas  # every lemma the guide names still exists
cargo test -p formal-lean --test spec          # the Rust answers what the spec answers
cargo test -p formal-service --test spec_sessions  # every proof of the spec holds, and no cheat does
cargo test -p formal-cli --test budget             # formal check prints what was recorded
cargo test -p formal-cli --test run_code           # formal runs the command that answers for the code
cargo test -p formal-cli --test tasks              # a machine of threads ends in each way that the code can
cargo test -p formal-cli --test locks              # a model says what the code leaves in its locks
```

CI runs all of them sandboxed, in the six parallel jobs of `lean-suite`: the six `formal-lean`
suites, `spec_sessions`, `budget` with `run_code`, `model` with `tasks` and `locks`, the guards, and the GitHub Action. Each job fails before its tests if Lean
or the REPL is missing, so none of them can pass by skipping. The `lean` job, which the ruleset
requires, passes only when all six passed.

`tests/guards.toml` lists each check that can refuse a proof: the screen, the audit, the second Lean, con-ron
and the cache. Each entry holds an edit that turns one check off, and a test that must fail then.
`scripts/check-guards.py` copies the tree, and each test must pass there first. Then it makes one edit at a time
and runs the test. It fails when the test still passes, and when the text of the edit no longer occurs once in the file.
One edit does not let a bad proof through: a declaration that the kernel refuses also has no export for con-ron.
Its test then fails on the message. A new check that can
refuse a proof needs an entry there. The idea comes from the guard mutation checks of
[Anneal](https://github.com/google/anneal/blob/main/docs/how-anneal-earns-trust.md).

```sh
python3 scripts/check-guards.py                  # all of them
python3 scripts/check-guards.py --only con-ron   # those whose name holds this text
```

A pull request that changes only `site/`, `CHANGELOG.md` and the version line skips the `lean-suite`, `lean`,
`setup` and `action` jobs, and the `test-macos` and `setup-macos` jobs of `macos.yml`.
`scripts/touches-core.sh` decides, and `scripts/touches-core.test.sh` tests it in the
`installer` job. A push to `main`, a release and a failed script run every job.

macOS runs in workflows of its own, so a macOS runner that never comes blocks nothing.
`macos.yml` holds `test-macos` and `setup-macos`. `release.yml` publishes the Linux binaries
and `install.sh`. When it succeeds, `macos-release.yml` builds both macOS binaries from the
tag and attaches them to the same release. GitHub cancels it when no Mac is free. `macos-retry.yml` then starts it again
each hour, until the latest release has both binaries. `scripts/retry-macos.sh` decides, and `scripts/retry-macos.test.sh`
tests it in the `installer` job. It does not start a build again that failed on a machine. For that one and for an older
release, run `macos-release.yml` by hand with the tag.
Until it succeeds, `install.sh` on a Mac fails its download and says that the macOS binary
comes after the Linux ones. `scripts/install.test.sh` tests that message in the `installer` job.

The `lean (action)` job runs the GitHub Action in `action.yml` on `spec/`, with a formal
built from the checkout. The `action` job runs it the way another repository would: it
installs the latest release, sets up Lean through the action's cache, and checks
`tests/fixtures/lean_spec/Demo.lean`, whose properties formal proves on its own. The
`setup` job runs the `formal setup` of the checkout on a fresh machine, then checks
`Demo.lean` and a refuted spec without Mathlib. The action calls
`scripts/check-specs.sh`, which `scripts/check-specs.test.sh` tests with a stub
formal in the `installer` job. Its `answers` command is
`rust/formal-lean/examples/answers.rs`, which shares the answer table with
`formal-lean/tests/spec.rs`.

## Benchmark

`bench/` measures whether formal reduces wrong "verified" claims (#24). It is outside
CI and outside the Rust workspace. `bench/README.md` says how to run it.

- `bench/tasks.toml` lists the tasks, and `bench/vendor/` holds their upstream code.
  Copy a new function from its project at a pinned commit, never write one.
- `bench/hunts/` describes tasks from real projects, and `bench/hunt.py` runs them. Its README holds the results and
  what limits them. `uv run bench/hunt.py check` must pass after any change there or in `bench/hidden/hunts/`.
- `bench/hidden/` is what the agent never sees: the seeds, the property tests and the answers of `bench/hunts/`.
  `uv run bench/bench.py check` must pass after any change to the seeds or the tests there. It does not read `hunts.toml`.
- `bench/models/` holds Lean models of vendored functions and the translation bugs
  `bench/translate.py` plants in them. `uv run bench/translate.py check` must pass after any
  change there.
- `bench/protocols/` holds the Lean models of ten specifications of TLAPS-Bench, and the proofs that
  agents wrote for them. `EtcdRaftFull.lean`, `HashicorpRaft.lean`, `IvyTlb.lean` and `OpenAddressing.lean` there are larger,
  and only `kept` includes them without `--only`. Seven more small ones, in `ALONE` of `bench/protocols.py`, run only
  with `--only`. An agent wrote the proofs of the safety of `AtomicBakery` and `AlternatingBit` there, and `spec_sessions` checks them. `bench/protocols_raft_tlc.py` and `bench/protocols_hashicorp_tlc.py` compare the two
  Raft models with TLC. `bench/protocols_tlc.py` compares the others, through a `<Name>Small.lean` when there is one.
  `uv run bench/protocols.py kept` must prove all 45 properties after any change there.
- `bench/ic3syn/` holds the models of the 29 protocols of IC3Syn that the tests do not check. Its README says which
  ones **formal** proves alone. An agent wrote the two proofs in its `proofs/`, and `spec_sessions` checks them. Run each one again with
  `formal check` before you change that table.
- `bench/held_out/` holds models that were chosen before any run, to see what a change to the learner or to the search for a measure does elsewhere. Run each one
  again with `formal check` before you change its table. For a new test on unknown models, choose new ones. An agent wrote the proofs in its `proofs/`, and
  `spec_sessions` checks them.
- `docs/proofs.md` lists the proofs of the three folders above, from the record `bench/proofs.json`. After a change to a model, to a proof
  file or to what **formal** proves alone, run `uv run bench/proofs.py --only <Model>`. It checks the model and writes both files.
  `formal-cli/tests/proofs_page.rs` holds the page and the website to the record.
- `bench/claims.toml` holds specs that state a requirement and specs that miss part of it.
  `uv run bench/claims.py check` must pass after any change there.
- `bench/slean.py` compares formal on Lean with formal on slean, and `bench/slean.md` holds the result. slean is
  third party code, so run it only in the sandbox of that script.
- `uv run --with pytest pytest bench/test_bench.py bench/test_hunt.py bench/test_protocols.py bench/test_slean.py bench/test_translate.py bench/test_proofs.py` tests the scripts.

## Releases

Every pull request is a release. It bumps `version` in `rust/Cargo.toml` (and
so `Cargo.lock`) as one of its own commits, following semver:

- major — something that worked stops working: a route, a body field or a
  status code in `responses.json`, a CLI command or flag, or a configuration
  variable is removed or changes meaning.
- minor — something new: a route, a command, a flag, a variable, a hint rule.
- patch — everything else: fixes, docs, CI, refactors.

Each release has a section `## <version>` in `CHANGELOG.md`. It says in plain words what changes for a user,
under Added, Changed, Fixed or Removed. Name each removal and what to use instead. Keep each entry on one
line, because the release page shows each line break. A change that a
user cannot notice gets one line. `scripts/changelog.sh <version>` prints the section. The `installer` job runs it
for the version in `rust/Cargo.toml`, so a pull request without a section fails. The release page shows the
same text above the list of pull requests.

Two pull requests open at once both bump from the same base; whichever merges
second rebases and bumps again. Once a pull request merges, run
`scripts/release.sh <version>` on `main` to tag it.

The script runs from a clean `main` that matches `origin/main`, refuses a
version `rust/Cargo.toml` does not already carry, then tags `v<version>` and
pushes the tag. It asks before pushing; `--yes` does not, which a shell with no
input needs. The tag runs `release.yml`, which builds the Linux binaries `install.sh`
downloads and refuses a tag that does not match `rust/Cargo.toml`. `macos-release.yml`
then attaches the macOS binaries.

## Sources

Before you design a change to the search, the learner, the checks or the speed, search arXiv for the latest papers on the topic.
Do it again for each new topic, because an earlier search gets old. Read the paper itself, not only its abstract, before you build on
it. When no paper fits, say so in the pull request.

Cite every paper that a change draws on, with its arXiv link. Give the authors, the title, the
venue when there is one, and the link. Write the citation where the work lands: the README of the
fixtures it shapes, the pull request description, and the page of the site that shows it. A paper
with no arXiv version gets its DOI or its venue page, and the citation says that no arXiv version
exists. `tests/fixtures/machines/README.md` lists the papers behind the machines and the learner.

## Commits and pull requests

No `Co-Authored-By` trailer on commits, and no "Generated with Claude Code" line
in pull request descriptions.

Work starts from a GitHub issue. A pull request names the issue it closes with
`Closes #<n>` in its description. Each issue belongs to a milestone, and a milestone
groups the issues of one theme, such as spec handling or the sandbox. A pull request
is still its own release, as the section on releases says.
