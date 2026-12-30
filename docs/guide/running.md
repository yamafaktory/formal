# Running formal

This page covers the HTTP interface, the installation, the configuration, the warm Leans, the cache and the sandbox.

## API reference

`formal serve --background` starts the server and returns once it answers. `formal stop` stops it.

`formal serve` listens on `127.0.0.1:1337` (`FORMAL_HOST`, `FORMAL_PORT`).
`GET /openapi.json` gives the full schema of every request and response.

| Endpoint | Purpose |
|---|---|
| `GET /health` | Answers when the server is up |
| `GET /openapi.json` | The full schema |
| `GET /guide` | The workflow, the spec file schema and the topic list |
| `GET /guide/{extract\|formalize\|tactics\|machines}` | The instructions for one phase |
| `POST /session` | `{"spec_file": path, "root"?: path}`, `{"spec": path}`, or `{"properties": [...]}` |
| `GET /session/{id}` | The current state of a session |
| `POST /session/{id}/check` | `{"proofs": {id: lean}}`, or `{"proof_files": {id: path}}` |
| `GET /session/{id}/proof/{property_id}` | The proof Lean accepted for one property |
| `DELETE /session/{id}` | Close a session early |

A session expires after `SESSION_TTL_MINUTES` of inactivity (default 60). Inline
`properties` suit a one off check, but nothing carries over to a later run. Paths in
`proof_files` must be absolute, like `spec_file` and `spec`.

## Installation

A release publishes the Linux binaries first. The macOS binaries follow when the
"macOS binaries" workflow succeeds, and its badge in the README shows its status. Until then, the
script stops on a Mac and says that the macOS binary comes after the Linux ones.

`formal setup` is enough for a spec and its proofs in core Lean. `formal setup --mathlib` downloads Mathlib's prebuilt
oleans, the compiled Lean modules (several GB). It also builds the [Lean REPL](https://github.com/leanprover-community/repl), which
keeps Mathlib loaded. Restart a running server afterwards so that it uses the REPL. Both commands are safe to run again: they
skip the steps already done.

The binary carries its own Lean project and creates it under `~/.local/share/formal`. You
do not need to clone this repository. A binary built from a clone keeps its Lean project
and results inside the clone instead.

`formal setup` keeps the Lean that an existing project pins. When that Lean is not the one
the binary ships, `formal setup` and `formal status` name both versions. To move the
project, move it away and run `formal setup` again, then restart a running server. A
server keeps the Lean it started with. The proof cache keeps an answer only for the Lean
and the packages that it was checked under.

**formal** uses an elan already on the system and leaves the shell configuration unchanged.

## Configuration

**formal** reads an optional `.env` file in `FORMAL_HOME`. Environment variables override
it. `formal status` prints the values in use and names any key in `.env` that nothing
reads.

| Variable | Meaning |
|---|---|
| `FORMAL_HOST` | Address the server listens on (default `127.0.0.1`) |
| `FORMAL_PORT` | Port the server listens on (default `1337`) |
| `SESSION_TTL_MINUTES` | How long an idle session lives (default `60`) |
| `LEAN_TIMEOUT` | Seconds before a Lean check times out (default `120`) |
| `FORMAL_SANDBOX` | `auto` (default), `bwrap` or `sandbox-exec` to require the sandbox, or `off` |
| `FORMAL_WARM` | How many warm Lean processes keep each header loaded: `on` or unset for one, a number for more, `off` for none |
| `FORMAL_LANES` | How many proofs of one check are checked at once, how many of the runs that open a spec go side by side, how many properties **formal** proves or learns facts for at once, and how many replays of one batch run at once, in con-ron and then in Doppio (default: half the hardware threads, at most 4) |
| `FORMAL_DOPPIO` | `off`, or the file of [Doppio](trust.md#doppio-on-request), one more kernel for each proof that con-ron accepts (default: the file that `formal setup --doppio` installed, if any) |
| `ELAN_HOME` | Where the Lean toolchain lives (default `~/.elan`) |
| `FORMAL_HOME` | The root for everything below (default: the clone, or `~/.local/share/formal`) |
| `LEAN_PROJECT_DIR` | The Lean project that holds the toolchain pin and Mathlib |
| `FORMAL_RESULTS_DIR` | Where results are saved |
| `PROOF_CACHE_DIR` | Where accepted proofs are cached (default `$FORMAL_RESULTS_DIR/cache`) |
| `PROOF_CACHE_TTL_DAYS` | Age after which the next save deletes an entry (default `7`). `0` keeps nothing: each save deletes every entry |
| `XDG_DATA_HOME` | Used to find the default `FORMAL_HOME` outside a clone |
| `NO_COLOR` | Turns off colour in progress output |

An `.env` from before **formal** dropped its model pipeline lists keys that **formal** no longer
reads. `formal status` names them so you can delete them.

## Warm Lean

Most of a cold Lean check goes to loading Mathlib, not to checking the proof. So the
server keeps Lean processes with Mathlib already loaded, and sends them every proof they
can take. It starts them when the server starts, inside the same sandbox as any other Lean
run.

Measured on one machine (Mathlib v4.29.0, 20 cores):

| | Cold: a new Lean per check | Warm |
|---|---|---|
| Two simple proofs | 2.65 s | 20 to 25 ms |
| `exact?` premise search | 7.0 s every time | 5 s once, then about 25 ms |
| One `POST /check`: three proofs, one recovered | 13.9 to 16.7 s | 1.2 s (5.9 s on the first request) |

A warm process reads one header, and takes a proof only when the proof has that header.
There are five headers: `import Mathlib`, no import, and one import of a module that
**formal** imports in the files it writes: `FormalGround`, `FormalLearn` or `Plausible`.
Any other header runs cold, and so does any file that runs code. Warm checks share a
process, so code run by one proof could write a false answer for the next. That is one more
reason **formal** refuses proofs that can run code. Every warm check starts from the same
environment, so declarations do not carry over from one check to the next.

The server starts the processes for `import Mathlib` at once, and those for any other header
on first use. `formal check` on a spec without imports starts the processes for its own files
in the background at its first Lean run. A check that needs a process before it is ready
starts it itself. A cached run starts none. A warm process elaborates the theorems of a file
in parallel, as a cold Lean does.

Measured on the machines of `tests/fixtures/machines/`, without the cache, Lean 4.35.0 on
20 cores:

| Spec | Every file cold | Warm |
|---|---|---|
| Lockserv | 17.0 s | 13.4 s |
| ShardedKv | 34.0 s | 28.7 s |
| TwoPhaseCommit | 6.9 s | 6.7 s |
| RicartAgrawala | 4.9 s | 2.7 s |

A warm process runs one check at a time. `FORMAL_WARM=3` keeps three for each header, and
each check takes a free one. When all of them are busy, the check runs cold instead of waiting. In a
test with three requests at the same moment, one process sent one request cold (2.9 s).
Three processes kept all three warm (0.12 s or less).

- **Timeouts.** A check that runs past `LEAN_TIMEOUT` stops its process. A later check
  starts a new one.
- **Memory.** A warm process shows about 6.3 GB resident, but most of that is Mathlib's
  files, which all processes share. The first process takes about 600 MB of available
  memory, and each further process about 650 MB.
- **Replacement.** A process keeps about 300 KB for every check it runs, so **formal**
  replaces it after 1,000 checks.

`formal status` shows whether warm checking is on. Without the REPL, **formal** says so once
for each header and checks everything cold. `formal setup` builds the REPL, with or without
`--mathlib`. Without Mathlib, it clones the REPL at the tag the manifest pins and builds it
there, as it does Plausible. For a Lean project that an older **formal** created,
`formal setup --mathlib` first adds the REPL to `lakefile.toml`, at the tag that matches the
project's `lean-toolchain`. It changes nothing else and downloads nothing from Mathlib.

## Proof cache

**formal** writes every proof that Lean accepted and the audit passed to disk, and reuses it.

**The key is what is being proved:** the function source, the property kind, and the
`formal` statement. **formal** normalises operator spelling and spacing, so
`∀ x, p x → q x` and `forall x, p x -> q x` count as one statement.

**The key leaves the prose out on purpose.** Descriptions, preconditions and
assumptions are English, and English varies between writers and between runs. With prose
in the key, every rephrasing meant a new key and a new proof of something already proved.
Across the 148 properties of a real run, the function, the kind and the statement
distinguished all of them. That is an observation about that corpus, not a theorem: the
distinctness of keys rests on SHA-256.

That choice has a cost: two callers can agree on a statement but model it differently.
So a cache hit reports the description and assumptions recorded with the proof. Read them. If that model is not yours, change the
`formal` statement so that it says what you mean.

**formal** caches only proofs that Lean accepted and the audit passed. A proof that someone sent
must also pass the second check. It never caches a failure, a proof that contains `sorry`, or a
proof it refused.
Cache entries from before the axiom audit or the second check are not trusted: **formal** checks
each one again on first use.

The cache holds one JSON file per entry under `PROOF_CACHE_DIR`. The next save deletes
entries older than `PROOF_CACHE_TTL_DAYS`. The cache only saves time: when a write fails,
**formal** logs it and the result stays the same.

## Sandbox

**formal** refuses proofs that can run code, but Lean itself remains a program that runs
input written by a model. So **formal** also runs Lean inside
[bubblewrap](https://github.com/containers/bubblewrap) on Linux:

- **No network,** so a proof cannot send out anything it reads.
- **No home directory.** A temporary file system hides it, so `~/.claude`, `~/.ssh` and
  `~/.aws` stay invisible.
- **No sockets of the machine.** A temporary file system hides `/run` too.
- **A read only root,** with the Lean toolchain mounted read only.
- **No writable directory.** The project and the modules that Lean trusts stay read only.
  While **formal** compiles a native program, the build writes only in a fresh folder.
- **Fewer system calls.** The kernel refuses `io_uring`, `bpf`, `userfaultfd`, kernel modules, the
  key store, mounts and new namespaces. A program can open Unix, IP and netlink sockets only, and
  a 32 bit program cannot run. When root runs **formal**, Lean gets none of the powers of root.
  The command of `--run` gets the same limits, so a container or a browser with its own sandbox
  cannot start there. The filter works on x86-64 and on ARM64.

Install bubblewrap (`pacman -S bubblewrap`, `apt install bubblewrap`) to turn it on.
Without it, Lean runs outside a sandbox and **formal** warns once per run.
`FORMAL_SANDBOX=bwrap` makes a missing bubblewrap an error, and `off` turns the sandbox
off. `formal status` shows which one applies. A `formal check` that launched Lean outside
the sandbox ends its answer with a line that says so and why, after a refusal too:

```
! Lean ran outside the sandbox, because no sandbox can run here. FORMAL_SANDBOX=bwrap, or sandbox-exec on macOS, refuses such a run.
```

A run that takes every answer from the cache launches no Lean and prints no such line. The
line does not change the exit code. Set `FORMAL_SANDBOX=bwrap` in CI to make an
unconfined run fail instead. The idea comes from Anneal, which marks a result as tainted
when it ran without its sandbox
([threat model](https://github.com/google/anneal/blob/main/THREAT_MODEL.md)).

On macOS, **formal** runs Lean inside `sandbox-exec`, which macOS ships. Its profile keeps the
same rules:

- **No network,** and no socket of the machine.
- **No system services** reachable through Mach lookups.
- **No home directory,** and no temporary folder of the machine.
- **No other process,** to signal or to read, and no shared memory.
- **No writable directory,** except the fresh folder of a native build.

Apple marks `sandbox-exec` as deprecated, but macOS still ships it.
`FORMAL_SANDBOX=bwrap` and `FORMAL_SANDBOX=sandbox-exec` both require the sandbox.

The sandbox costs nothing measurable: 3.19 s with it and 3.31 s without, for a cold proof
that imports Mathlib.

The server listens on localhost, and `POST /session/{id}/check` runs Lean that the caller
sent. Do not expose it beyond the loopback interface.

## Updating Lean dependencies

`lean_project/lake-manifest.json` pins the exact commit of Mathlib and of everything it
pulls in. `lakefile.toml` names a revision only for the direct dependencies, so the
manifest is what pins the rest. `formal setup --mathlib` skips `lake update` whenever the
manifest exists.

To move to a newer Mathlib:

1. In `lakefile.toml`, bump both `rev` values. Mathlib and the REPL use the same Lean
   version tag.
2. Bump the version in `lean-toolchain`.
3. Regenerate the manifest and the build, then commit:

   ```sh
   cd lean_project
   lake update && lake exe cache get && lake build Warmup repl
   ```

Check a proof afterwards. A Mathlib update can break proofs that rely on lemma names or on
`simp` behaviour that changed.
