# How formal checks a proof

formal checks a spec itself: `POST /session` with `{"spec": path}`.
`formal-core/src/lean_spec/` reads the spec and composes each proof after it. A
header line `import Spec.<Name>` reads `<Name>.lean` from the directory of the spec the
session opens on, for nested imports too.
`LeanSpec::source` is what Lean reads: the imported specs in dependency order, then
the spec, under one header of their real imports. Every cache key digests
`LeanSpec::key_source`: the source without its comments, its trailing spaces and its blank
lines, except inside a string (`lean_text::key_text`). A key that digests a file formal built
from the spec digests it through `key_text` too. The key of a property (`LeanSpec::key`) leaves out
each other property that nothing in the spec names. Lean says where each declaration of type `Prop`
starts and ends, under the imports of the spec and of the proof, and names none that another
constant of the file sits under or uses. `LeanSpec::ranges` builds the file that prints it, and
`Session` asks once for each set of imports and caches each answer under the whole spec. A spec
with one property has nothing to leave out, so `Session` does not ask. A
declaration is left out only when it starts with `def <name>`, holds no `by`, `do` or
`decreasing_by`, and its name appears nowhere else in the spec or in the proof. A name can reach it
only through its text, because the screen refuses a macro or an elaborator. A proof that names such
a property holds under `LeanSpec::proved_key`, which keeps it. `Session` saves a proved property
under both keys, and serves a cached proof only when the key of its own proof finds it.
The
composed file ends with `#formal_holds "<id>"`, which finds `<id>.holds` by name and
requires its type to be the property. Like `#formal_audit`, it is defined in the
`FormalAudit` module (`formal-lean/lean/FormalAudit.lean`). Every check imports it through
`FormalCheck` before the proof, so no notation or variable in the proof can change what it does.
`Checker::check_all_against` composes at the Lean boundary, so the screen, the recovery
chain and the cache all see the proof alone. Each proof text of a spec costs its own
Lean run: one file cannot hold the spec once per proof, so different proofs are never batched. Submissions
with the same text share one run (`by_proof`), which ends with a `#formal_holds` for each, and the second
Lean confirms each. An error on a line of the proof is then the error of each property. A failure of the
second check, and an error on no line of the proof that names the theorem of one property, send each
through a run of its own (`needs_each_alone`). `formal check` gives a property without a file a file in
`proofs/<Namespace>/` that declares its theorem, first the one that declares the most open theorems
(`proof_files`). It tries the next such file when that proof fails, and then its own tactics (`submit`).
`formal check --draft <file>` gives an unfinished proof file one Lean run (`formal_service::draft`) and
prints what Lean rejects in each declaration. `#formal_declared`, in
`formal-lean/lean/FormalDraft.lean`, says where each declaration starts and ends
(`Composed::declared`), so an error outside one gets no name. Lean warns about each `sorry`, so a draft
refuses to run when the file or its spec names `warn.sorry`. It runs Lean cold (`Runner::draft`),
because Lean then checks the theorems of the file in parallel, and it skips the audit and the second
check. So it never says that a property holds. A draft gets the same screen and the same blanked
comments as any proof. `formal check` takes a cached proof only when it knows the proof files of the
property (`reopen_changed`). It knows them when the proof is the text of the only file, or when
`Session::keep_files` marked the same texts together at the last proof. So one of two files that goes
away sends the property back to Lean. A property without any file keeps its cached proof, because a
proof that came through `POST /session` has no file.
`Checker::check_all_against` runs their first checks in parallel instead, on `Runner::lanes`
threads (`FORMAL_LANES`, by default half the hardware threads and at most 4). Then a proof that
failed goes through the recovery chain alone, in the order asked, so its tactics never share the
warm Lean or their time. `Runner::try_problems` replays the proofs of a batch in con-ron on the
same lanes. The lanes count for one check: two requests at once run twice as many Leans.
Once Lean gives a spec's answers, `Sessions::open_spec` runs the files that do not depend on each
other on the same lanes: the separation, the walk and the search, and the mutation when
`Sessions::open_weighed` opens the spec for `formal check`. The evaluation runs alone before them,
because it can fail, and it settles which functions draw no input at their bounds.
On a spec property the recovery chain starts with `LeanSpec::opening`, which unfolds the
property and the spec's definitions. A Mathlib tactic in a file without Mathlib fails the
whole chain, so the chain holds one only when the composed file imports Mathlib.
`formal check` runs the chain on each property that has no proof file.

`lean_text::screened` is the screen of a proof and of a spec. It refuses what `runs_code` finds and
each command of formal's own, because `#formal_maybe` drops the errors of the command after it. A
new command gets a name that starts with `#formal_`, so that the screen refuses it. `cached_proof`
screens a cached proof again, so a new rule also reaches the proofs an older formal kept.
`states_only` refuses `proof_wanted` and its kind in a proof, because Lean reports no error for
them. `warm_command` asks `runs_code` alone, because the files formal writes hold these commands.

A check can print any verdict, because the screen is a list of words. So `Checker::check_batch`
hands each pass of a proof someone sent to `Verifier::recheck`, or a whole batch to
`Verifier::recheck_batch`. `Verifier::check` ends the file with `#formal_export`, which writes the
declarations of the file through Lean's exporter, and `Verifier::verify` does not. `Runner::recheck` gives that text to a second
Lean, which reads the spec alone and runs `#formal_recheck`. Both commands are in
`formal-lean/lean/FormalCheck.lean`. The second Lean takes each name the spec defines from the spec,
replays the rest through the kernel, and requires `<id>.holds` to state the property on the
standard axioms. It never runs proof code, so its warm pool is apart from the one that checks
proofs. It asks its kernel environment which names the spec defines (`declared`), because `env.contains` leaves out
the names that Lean makes on demand, such as the splitter of a `match`. `formal check` starts it for the header `""` with the warm Leans of a spec in core Lean.
Without a spec it replays, reads axioms and prints each confirmed theorem's statement with the
proof's own constants it names (`uses`), which `Outcome::proved` and the `proved` field
of the check answer carry. A printed statement pins nothing when `uses` is not empty. `statement` tries
short texts first and longer ones after them, and keeps the first one that Lean reads back as the same
statement (`readsBack`). A hole in that text counts only when it is the proof of a proposition that the
text shows. Each step gets its own budget, so a text never costs the check its time. When no text
reads back, `statement` adds a marker to the longest one. Never show a text without that marker when
Lean did not read it back. `withPlainBinders` first renames each variable whose name is no plain word,
because such a name could forge a part of the statement or hold a tactic that Lean then runs. `withDeclared` adds the
declarations of a proof without compiling them, and with no instance and no notation of the proof.
Keep it so, because Lean could otherwise run a tactic of the proof while it reads the text. `check_batch` fails a
proof that declares a theorem the second Lean did not confirm. In a batch it answers once for each
`Batch<n>`, with a replay of its own. When the second Lean confirms a scope, it prints the full
export of what it confirmed, down to the prelude (`fullExport`). `Runner::independent` replays
that text in con-ron, from the `bin` of Lean's toolchain, and a proof passes only when con-ron
accepts it too. con-ron declines an operation such as `Nat.land` when the export does not hold
`Nat.pow` and `Nat.div` before it, so each export starts with these two (`certificates`).
When `formal setup --doppio` installed Doppio (`Paths::doppio`) or `FORMAL_DOPPIO` names its file, `Runner::replay_in_doppio`
replays in Doppio each export that con-ron accepted (`run/doppio.rs`). It runs only the file with the digest in `DOPPIO_DIGEST`, because Doppio's theorem covers no other. A new
version of Doppio changes `DOPPIO_URL` and `DOPPIO_DIGEST` together.
A verdict needs the exit status and the printed line: bubblewrap exits with 1 when it cannot start a program, which
is also Doppio's status for a refusal. Doppio accepts an empty file, so never give it an export that con-ron did not
read first. Any other end, a timeout included, is no verdict: it marks the result `undecided`, and `can_cache` keeps
that proof out. `Session::keep_files` then keeps no trace of its files either, because an older cached proof would
otherwise answer for them. `lean_identity` names Doppio, so an entry from a check without it does not count with it.
The warm REPL keeps each export it printed, so the recheck Lean starts again
after 20 checks. A batch gets one second check timeout for each `Batch<n>`. A proof that formal writes from the spec alone holds no
code from anyone else and is not checked again. The cache keeps a verified proof under
`ProofCache::save_trusted`, stamped with the digest of `FormalCheck`, and a proof without that
stamp is checked again. `FormalCheck` declares no keyword but its two commands, because every
check imports it. Every entry is also stamped with the audit module, what `lean --version` says
and the project's `lake-manifest.json`, so an answer holds only under the Lean and the packages
that gave it. A `Runner` keeps the Lean the project pinned when it first asked. The cache asks
`Runner::lean_identity` on its first load or save, and keeps nothing until Lean gives a version.

`formal approve <spec>` writes `<Spec>.lock` next to the spec: the digest of each file in
`LeanSpec::files`, byte for byte, and of each named declaration in them (`formal_core::spec_lock`).
formal's own library and the definitions it adds to a machine stay out, so a new formal moves no
lock. When a lock exists, `formal check`
compares the spec with it before it runs Lean, and a spec that differs exits with code 3 and the
declarations that changed. `scripts/check-specs.sh` stops at any exit code from 2 up.

`formal-service/tests/spec_sessions/` checks every proof of every spec in `spec/`
through a session, and holds the check to proofs that try to cheat.
`tests/fixtures/cheats/` holds ten cheats from papers, each a false proof that plain Lean accepts.
The specs use core Lean only.
