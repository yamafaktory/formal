//! Check caller-supplied Lean proofs.
//!
//! Syntax screening, one batched Lean run, and the recovery chain. An agent that
//! writes its own Lean drives this directly.
//!
//! Two invariants here are not visible from a return value and exist to keep the
//! caller's bill down: a malformed proof must never cost a Mathlib import, and an
//! outcome must never carry the full Lean output.

use std::{
    collections::HashMap,
    sync::{
        Mutex,
        PoisonError,
        atomic::{
            AtomicBool,
            Ordering,
        },
        mpsc,
    },
    thread,
    time::{
        Duration,
        Instant,
    },
};

use formal_core::{
    hints::Table,
    lean_spec::{
        Breaking,
        Broken,
        Clauses,
        InductiveProof,
        LeanSpec,
        Ranking,
        Search,
        declared_theorems,
        read_breaking,
        read_finite,
        read_learned,
        read_ranking,
        remembering,
    },
    lean_text::{
        blank_comments,
        imports,
    },
    proof_cache::is_word_char,
};
use formal_lean::{
    audit,
    lanes::in_parallel,
    logger::{
        Tag,
        log,
    },
    run::{
        Captured,
        RECHECK_FAILED,
    },
    verifier::{
        BatchEntry,
        LeanError,
        LeanResult,
        Proved,
        as_auto_tactic_attempt,
        as_premise_search,
        auto_tactics,
        check_syntax,
        imports_mathlib,
        replace_proof,
        suggested_tactic,
    },
};
use serde::Serialize;

/// What the tactic chain gets before it is abandoned.
pub const AUTO_TACTIC_TIMEOUT: Duration = Duration::from_secs(20);

/// The goals the memory of `formal_first` keeps, the latest ones.
pub const MEMORY_GOALS: usize = 2000;

const LEARN_SIZE: u32 = 3;

const CHOOSE_SIZES: [u32; 2] = [2, 3];

/// The same, for [`Clauses::Equal`].
const DEEP_SIZES: [u32; 2] = [3, 4];

const LEARN_TIMEOUT: Duration = Duration::from_mins(1);

pub(crate) const FINITE_SIZES: [u32; 2] = [2, 4];

const FINITE_TIMEOUT: Duration = Duration::from_secs(10);

const INVARIANT_TIMEOUT: Duration = Duration::from_secs(6);

pub(crate) const SYMBOLIC_STEPS: u32 = 3;

const SYMBOLIC_TIMEOUT: Duration = Duration::from_secs(10);

/// What premise search gets.
///
/// `exact?` searches all of Mathlib. A hit costs about 8s; this caps what a miss
/// can waste, since a miss is pure overhead on top of the retry that follows.
const PREMISE_SEARCH_TIMEOUT: Duration = Duration::from_secs(30);

const COMES_WITH_MATHLIB: [&str; 5] = ["Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets"];

/// What a caller is told when Lean gave up rather than disagreed.
const NO_DIAGNOSTIC_HINT: &str = "Lean failed without reporting a position, which usually means it crashed or hit a \
                                  limit rather than rejecting the proof: a blown `maxRecDepth`, `maxHeartbeats`, or \
                                  a tactic that diverged. Reduce what the tactic has to chew on — case-split by hand \
                                  instead of `decide` over a large finite type, and prefer `simp only [...]` with \
                                  named lemmas over bare `simp`. Raising the limit usually moves the failure rather \
                                  than removing it.";

/// What a caller is told when the proof never reached Lean.
const SYNTAX_HINT: &str =
    "The proof was rejected before Lean ran — fix what the error names first.";

/// How much of Lean's output is worth keeping when it named no position.
const OUTPUT_TAIL_LINES: usize = 12;

/// One Lean theorem to check, identified by a caller-chosen id.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Submission {
    /// What the caller knows this proof as.
    pub id: String,
    /// The proof.
    pub lean_code: String,
}

impl Submission {
    /// A proof to check under an id.
    #[must_use]
    pub fn new(id: impl Into<String>, lean_code: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            lean_code: lean_code.into(),
        }
    }
}

/// Whether a proof was accepted.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Status {
    /// Lean accepted it.
    Verified,
    /// It was rejected, by Lean or before Lean saw it.
    Failed,
}

/// The verdict on one submission.
///
/// Carries the first error and its hint rather than the full Lean output: a
/// Mathlib failure runs to thousands of tokens, and everything past the first
/// error is noise to whoever has to write the next attempt.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Outcome {
    /// The id it was submitted under.
    pub id: String,
    /// Whether it was accepted.
    pub status: Status,
    /// The proof that was accepted, which is not always the one submitted.
    pub lean_code: String,
    /// The first thing Lean objected to.
    pub error: String,
    /// Where it objected.
    pub line: Option<u32>,
    /// Which column.
    pub col: Option<u32>,
    /// What to do about it.
    pub hint: String,
    /// Whether a Lean verdict is what produced this.
    ///
    /// Set where a [`LeanResult`] becomes an outcome and nowhere else, so a
    /// hand-built outcome — the way a stubbed verifier reaches this code — cannot
    /// claim to have been checked.
    pub checked: bool,
    /// Whether the recovery chain, not the caller, produced the accepted proof.
    pub recovered: bool,
    /// The theorems the second check confirmed, when no spec says what the proof is for.
    pub proved: Vec<Proved>,
}

impl Outcome {
    /// A verdict that named no Lean run.
    #[must_use]
    pub fn rejected(
        id: impl Into<String>,
        lean_code: impl Into<String>,
        error: impl Into<String>,
        hint: &str,
    ) -> Self {
        Self {
            id: id.into(),
            status: Status::Failed,
            lean_code: lean_code.into(),
            error: error.into(),
            line: None,
            col: None,
            hint: hint.to_string(),
            checked: false,
            recovered: false,
            proved: Vec::new(),
        }
    }

    /// Whether Lean accepted the proof.
    #[must_use]
    pub fn verified(&self) -> bool {
        self.status == Status::Verified
    }
}

/// Whether a verdict has earned a place in the durable cache.
///
/// The cache outlives the run, so a wrong entry is served as truth indefinitely.
/// A session verdict only has to be right now; this has to be evidenced.
#[must_use]
pub fn can_cache(outcome: &Outcome) -> bool {
    outcome.verified()
        && outcome.checked
        && !mentions_sorry(&outcome.lean_code)
        && check_syntax(&outcome.lean_code).0
}

/// Whether two properties failed on the same error of the same proof.
#[must_use]
pub fn same_failure(one: &Outcome, other: &Outcome) -> bool {
    one.status == Status::Failed
        && other.status == Status::Failed
        && one.lean_code == other.lean_code
        && (one.line, one.col, &one.error) == (other.line, other.col, &other.error)
}

fn mentions_sorry(lean_code: &str) -> bool {
    lean_code.match_indices("sorry").any(|(at, word)| {
        let before = lean_code[..at].chars().next_back();
        let after = lean_code[at + word.len()..].chars().next();
        !before.is_some_and(is_word_char) && !after.is_some_and(is_word_char)
    })
}

/// How long something took, for a human reading a log.
#[must_use]
pub fn fmt_elapsed(elapsed: Duration) -> String {
    let seconds = elapsed.as_secs_f64();
    if seconds < 60.0 {
        return format!("{seconds:.1}s");
    }
    let whole = elapsed.as_secs();
    format!("{}m {}s", whole / 60, whole % 60)
}

#[derive(Debug)]
struct Assumed {
    facts: Settled<Vec<String>>,
    tried_again: bool,
}

/// What the checks found, and whether Lean's answers settled it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Settled<T> {
    /// What was found.
    pub found: T,
    /// Whether Lean answered, and did not time out or crash.
    pub by_lean: bool,
}

/// The proof by induction of the properties `ids`, and the spec it follows.
#[derive(Clone, Debug)]
pub struct Together<'a> {
    /// The spec the proof follows.
    pub spec: &'a LeanSpec,
    /// The properties the proof proves.
    pub ids: Vec<String>,
    /// The proof.
    pub proof: InductiveProof,
    /// How long Lean may take, when that is less than the invariants get.
    pub limit: Option<Duration>,
}

impl Together<'_> {
    fn ids(&self) -> Vec<&str> {
        self.ids.iter().map(String::as_str).collect()
    }
}

/// The proof by induction of the `.always` of each of `invariants`.
#[must_use]
pub fn inductive_together<'a>(spec: &'a LeanSpec, invariants: &[&str]) -> Together<'a> {
    Together {
        spec,
        ids: invariants.iter().map(|name| spec.always(name)).collect(),
        proof: spec.inductive_proof(invariants, invariants.len()),
        limit: None,
    }
}

/// The proof by induction of the `.always` of each of `invariants`, with the definitions of
/// the clauses `learned` in it.
#[must_use]
pub fn learned_together<'a>(
    spec: &'a LeanSpec,
    invariants: &[&str],
    learned: &[String],
) -> Option<Together<'a>> {
    let (extended, definitions) = spec.with_learned(learned)?;
    let names = learned_names(&extended, invariants, learned);
    let proof = extended.inductive_proof(&names, invariants.len());
    let shift = u32::try_from(definitions.lines().count() + 1).unwrap_or(u32::MAX);
    Some(Together {
        spec,
        ids: invariants.iter().map(|name| spec.always(name)).collect(),
        proof: InductiveProof {
            lean_code: proof
                .lean_code
                .replacen("\n\n", &format!("\n\n{definitions}\n\n"), 1),
            starts: proof
                .starts
                .iter()
                .map(|at| at.saturating_add(shift))
                .collect(),
            results: proof.results.saturating_add(shift),
        },
        limit: None,
    })
}

pub(crate) fn learned_names<'a>(
    extended: &'a LeanSpec,
    invariants: &[&'a str],
    learned: &[String],
) -> Vec<&'a str> {
    let every = extended.invariants();
    let from = every.len() - learned.len();
    invariants
        .iter()
        .copied()
        .chain(every.into_iter().skip(from))
        .collect()
}

fn confirmed(result: LeanResult, lean_code: &str) -> LeanResult {
    let Some(proved) = result.proved.as_ref().filter(|_| result.success) else {
        return result;
    };
    let missing: Vec<String> = declared_theorems(lean_code)
        .into_iter()
        .filter(|name| !proved.iter().any(|proved| proved.name == *name))
        .collect();
    if missing.is_empty() {
        return result;
    }
    LeanResult {
        success: false,
        errors: missing
            .into_iter()
            .map(|name| LeanError {
                severity: "error".to_string(),
                data: format!(
                    "the proof declares `{name}`, but the second check did not confirm it"
                ),
                ..LeanError::default()
            })
            .collect(),
        ..result
    }
}

fn refused(lean_code: &str) -> Option<LeanResult> {
    let (ok, refusal) = check_syntax(lean_code);
    (!ok).then(|| LeanResult {
        success: false,
        output: refusal,
        errors: Vec::new(),
        ..LeanResult::default()
    })
}

pub(crate) fn answered(result: &LeanResult) -> bool {
    result
        .first_error()
        .is_some_and(|error| error.position().0.is_some_and(|line| line > 0))
}

fn unbroken(search: &Search, end: u32, result: &LeanResult) -> Vec<String> {
    let broken: Vec<u32> = result
        .errors
        .iter()
        .filter_map(|error| error.position().0)
        .collect();
    let next = |at: usize| search.lines.get(at + 1).map_or(end, |(_, line)| *line);
    search
        .lines
        .iter()
        .enumerate()
        .filter(|(at, (_, start))| !broken.iter().any(|line| line >= start && *line < next(*at)))
        .map(|(_, (name, _))| name.clone())
        .collect()
}

fn induction_timeout(invariants: usize) -> Duration {
    AUTO_TACTIC_TIMEOUT + INVARIANT_TIMEOUT * u32::try_from(invariants).unwrap_or(u32::MAX)
}

/// What actually runs Lean.
///
/// A trait so the policy above can be tested without one. Python reached for
/// module-level functions and its tests patched them; the seam is the same, it is
/// just written down.
pub trait Verifier: Sync {
    /// Check one proof.
    fn verify(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult;

    /// Check one proof, and give up when `stop` says so.
    fn verify_until(
        &self,
        lean_code: &str,
        timeout: Option<Duration>,
        _stop: &dyn Fn() -> bool,
    ) -> LeanResult {
        self.verify(lean_code, timeout)
    }

    /// Check one proof that someone sent, keeping what [`Verifier::recheck`] needs.
    fn check(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.verify(lean_code, timeout)
    }

    /// Ask Lean about an unfinished file. What it accepts is not verified.
    fn draft(&self, lean_code: &str) -> LeanResult {
        self.verify(lean_code, None)
    }

    /// Check several in one invocation, or report that it could not be attributed.
    fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>>;

    /// The first module `lean_code` imports that comes with Mathlib, when Mathlib is not installed.
    fn missing_import(&self, _lean_code: &str) -> Option<String> {
        None
    }

    /// How many checks that do not depend on each other run at once.
    fn lanes(&self) -> usize {
        1
    }

    /// How long a check may take when it names no time of its own.
    fn limit(&self) -> Duration {
        Duration::ZERO
    }

    /// What the native program `program` prints for `input`, or nothing when there is no native
    /// program. Once `stop` holds, the compile and the run end.
    fn compute(
        &self,
        _program: &str,
        _input: &str,
        _timeout: Duration,
        _stop: &dyn Fn() -> bool,
    ) -> Option<Captured> {
        None
    }

    /// Compile the native program `program` now, so that a later `compute` finds it compiled.
    /// Once `stop` holds, the compile ends and leaves nothing behind.
    fn prepare(&self, _program: &str, _timeout: Duration, _stop: &dyn Fn() -> bool) {}

    /// The proof with the tactic chain in place of its own, or nothing if that would mean guessing.
    fn auto_tactic_attempt(&self, lean_code: &str) -> Option<String> {
        as_auto_tactic_attempt(lean_code)
    }

    /// The verdict on `lean_code` once a Lean that runs none of its code has checked a pass
    /// again, reading `spec` first: the text before the proof, and the properties it is for.
    fn recheck(
        &self,
        result: LeanResult,
        lean_code: &str,
        spec: Option<(&str, &[&str])>,
        timeout: Option<Duration>,
    ) -> LeanResult;

    /// The verdicts on one batch once a Lean that runs none of its code has checked each pass
    /// again.
    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)>;
}

impl Verifier for formal_lean::run::Runner {
    fn verify(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        Self::verify(self, lean_code, timeout)
    }

    fn verify_until(
        &self,
        lean_code: &str,
        timeout: Option<Duration>,
        stop: &dyn Fn() -> bool,
    ) -> LeanResult {
        Self::verify_until(self, lean_code, timeout, stop)
    }

    fn check(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        Self::check(self, lean_code, timeout)
    }

    fn draft(&self, lean_code: &str) -> LeanResult {
        Self::draft(self, lean_code)
    }

    fn verify_batch(
        &self,
        entries: &mut [BatchEntry],
        timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        Self::verify_batch(self, entries, timeout)
    }

    fn compute(
        &self,
        program: &str,
        input: &str,
        timeout: Duration,
        stop: &dyn Fn() -> bool,
    ) -> Option<Captured> {
        Self::compute(self, program, input, timeout, stop)
    }

    fn prepare(&self, program: &str, timeout: Duration, stop: &dyn Fn() -> bool) {
        Self::prepare(self, program, timeout, stop);
    }

    fn recheck(
        &self,
        result: LeanResult,
        _lean_code: &str,
        spec: Option<(&str, &[&str])>,
        timeout: Option<Duration>,
    ) -> LeanResult {
        Self::recheck(self, result, spec, timeout)
    }

    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        Self::recheck_batch(self, results, timeout)
    }

    fn missing_import(&self, lean_code: &str) -> Option<String> {
        if !self.paths().core_only() {
            return None;
        }
        imports(lean_code)
            .into_iter()
            .map(|import| import.module)
            .find(|module| {
                let root = module.split('.').next().unwrap_or_default();
                COMES_WITH_MATHLIB.contains(&root)
            })
    }

    fn lanes(&self) -> usize {
        Self::lanes(self)
    }

    fn limit(&self) -> Duration {
        self.timeout()
    }
}

/// The policy around a Lean run: what to screen, what to batch, what to retry.
#[derive(Debug)]
pub struct Checker<'a, V: Verifier> {
    verifier: &'a V,
    table: &'a Table,
    assumed: Mutex<HashMap<String, Assumed>>,
    stopped: AtomicBool,
    widened: AtomicBool,
    kept_runs: Mutex<HashMap<String, LeanResult>>,
    memory: Mutex<Vec<(u64, usize)>>,
}

struct Composing<'a, V: Verifier> {
    inner: &'a V,
    spec: &'a LeanSpec,
    ids: Vec<&'a str>,
}

impl<V: Verifier> Composing<'_, V> {
    fn composed(&self, lean_code: &str, run: impl FnOnce(&str) -> LeanResult) -> LeanResult {
        if audit::leaves_an_in_open(lean_code) {
            return audit::unaudited();
        }
        let composed = self.spec.compose_all(&self.ids, &blank_comments(lean_code));
        run(&composed.lean_code).map_lines(|line| composed.proof_line(line))
    }
}

impl<V: Verifier> Verifier for Composing<'_, V> {
    fn verify(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.composed(lean_code, |composed| self.inner.verify(composed, timeout))
    }

    fn check(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        self.composed(lean_code, |composed| self.inner.check(composed, timeout))
    }

    fn auto_tactic_attempt(&self, lean_code: &str) -> Option<String> {
        let composed = self.spec.compose_all(&self.ids, &blank_comments(lean_code));
        let chain = auto_tactics(imports_mathlib(&composed.lean_code));
        replace_proof(lean_code, &format!("{}{chain}", self.spec.opening()))
    }

    fn verify_batch(
        &self,
        _entries: &mut [BatchEntry],
        _timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        None
    }

    fn recheck(
        &self,
        result: LeanResult,
        lean_code: &str,
        _spec: Option<(&str, &[&str])>,
        timeout: Option<Duration>,
    ) -> LeanResult {
        let composed = self.spec.compose_all(&self.ids, &blank_comments(lean_code));
        let trusted = composed.before_proof();
        self.inner
            .recheck(result, lean_code, Some((&trusted, &self.ids)), timeout)
    }

    fn recheck_batch(
        &self,
        results: Vec<(String, LeanResult)>,
        timeout: Option<Duration>,
    ) -> Vec<(String, LeanResult)> {
        results
            .into_iter()
            .map(|(key, result)| (key, self.recheck(result, "", None, timeout)))
            .collect()
    }
}

fn composing<'s, V: Verifier>(
    inner: &'s V,
    spec: &'s LeanSpec,
    submissions: &[&'s Submission],
) -> Composing<'s, V> {
    Composing {
        inner,
        spec,
        ids: submissions
            .iter()
            .map(|submission| submission.id.as_str())
            .collect(),
    }
}

/// Put `outcomes` in the order the caller asked.
fn in_order(outcomes: &mut [Outcome], submissions: &[Submission]) {
    outcomes.sort_by_key(|outcome| {
        submissions
            .iter()
            .position(|submission| submission.id == outcome.id)
            .unwrap_or(usize::MAX)
    });
}

/// The submissions with the same proof, together, in the order asked.
fn by_proof(submissions: &[Submission]) -> Vec<Vec<&Submission>> {
    let mut groups: Vec<Vec<&Submission>> = Vec::new();
    for submission in submissions {
        match groups
            .iter_mut()
            .find(|group| group[0].lean_code == submission.lean_code)
        {
            Some(group) => group.push(submission),
            None => groups.push(vec![submission]),
        }
    }
    groups
}

/// Whether each property in `group` needs a run of its own. The first error is then on no line of
/// the proof, and it comes from the second check or names the theorem of one property.
fn needs_each_alone(result: &LeanResult, group: &[&Submission]) -> bool {
    !answered(result)
        && result.first_error().is_some_and(|error| {
            error.data.starts_with(RECHECK_FAILED)
                || group
                    .iter()
                    .any(|submission| error.data.contains(&format!("{}.holds", submission.id)))
        })
}

enum First {
    Refused(Outcome),
    Ran { result: LeanResult, took: Duration },
}

fn screened(submission: &Submission) -> Option<Outcome> {
    let (ok, syntax_error) = check_syntax(&submission.lean_code);
    if ok {
        return None;
    }
    log(
        Tag::Fail,
        &format!("{} ✗ syntax error: {syntax_error}", submission.id),
    );
    Some(Outcome::rejected(
        &submission.id,
        &submission.lean_code,
        syntax_error,
        SYNTAX_HINT,
    ))
}

impl<'a, V: Verifier> Checker<'a, V> {
    /// A checker over a given verifier and hint table.
    #[must_use]
    pub fn new(verifier: &'a V, table: &'a Table) -> Self {
        Self {
            verifier,
            table,
            assumed: Mutex::default(),
            stopped: AtomicBool::new(false),
            widened: AtomicBool::new(false),
            kept_runs: Mutex::default(),
            memory: Mutex::default(),
        }
    }

    /// The Lean that checks each proof.
    #[must_use]
    pub fn verifier(&self) -> &V {
        self.verifier
    }

    /// Start from the branch `formal_first` took on each goal in an earlier run.
    pub fn recall(&self, memory: Vec<(u64, usize)>) {
        *self.memory.lock().unwrap_or_else(PoisonError::into_inner) = memory;
    }

    /// The branch `formal_first` took on each goal, the latest last, at most [`MEMORY_GOALS`].
    #[must_use]
    pub fn memory(&self) -> Vec<(u64, usize)> {
        let memory = self.memory.lock().unwrap_or_else(PoisonError::into_inner);
        memory[memory.len().saturating_sub(MEMORY_GOALS)..].to_vec()
    }

    fn closing(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        let table: Vec<String> = self
            .memory()
            .iter()
            .map(|(key, branch)| format!("{key}:{branch}"))
            .collect();
        let result = self
            .verifier
            .verify(&remembering(lean_code, &table.join(",")), timeout);
        let mut memory = self.memory.lock().unwrap_or_else(PoisonError::into_inner);
        for line in result.printed() {
            let Some((key, branch)) = line
                .strip_prefix("formal_first ")
                .and_then(|taken| taken.split_once(':'))
            else {
                continue;
            };
            let (Ok(key), Ok(branch)) = (key.parse(), branch.trim_end().parse()) else {
                continue;
            };
            memory.retain(|(known, _)| *known != key);
            memory.push((key, branch));
        }
        result
    }

    /// Stop any learning in progress at its next stage, and any learning after it.
    pub(crate) fn stop_learning(&self) {
        self.stopped.store(true, Ordering::Relaxed);
    }

    /// Let learning run again.
    pub(crate) fn resume_learning(&self) {
        self.stopped.store(false, Ordering::Relaxed);
    }

    /// Whether learning was stopped.
    pub(crate) fn learning_stopped(&self) -> bool {
        self.stopped.load(Ordering::Relaxed)
    }

    /// Check each proof of a property of `spec`, with the spec put before it for Lean.
    ///
    /// A proof that several submissions share runs once for all of them. The first Lean runs go at
    /// once, on [`Verifier::lanes`] threads. Then each proof whose run
    /// failed goes through the recovery chain alone, in the order asked. The screen, the recovery
    /// chain and the outcome all see the proof alone, and a line in the outcome is a line of the
    /// proof.
    #[must_use]
    pub fn check_all_against(
        &self,
        spec: &LeanSpec,
        submissions: &[Submission],
        timeout: Option<Duration>,
    ) -> Vec<Outcome> {
        let mut outcomes = self.settle_groups(spec, &by_proof(submissions), timeout);
        in_order(&mut outcomes, submissions);
        outcomes
    }

    fn settle_groups(
        &self,
        spec: &LeanSpec,
        groups: &[Vec<&Submission>],
        timeout: Option<Duration>,
    ) -> Vec<Outcome> {
        let firsts = in_parallel(groups, self.verifier.lanes(), |group| {
            let composing = composing(self.verifier, spec, group);
            Checker::new(&composing, self.table).first(group[0], timeout)
        });
        groups
            .iter()
            .zip(firsts)
            .flat_map(|(group, first)| self.settle_group(spec, group, first, timeout))
            .collect()
    }

    fn settle_group(
        &self,
        spec: &LeanSpec,
        group: &[&Submission],
        first: First,
        timeout: Option<Duration>,
    ) -> Vec<Outcome> {
        if let First::Ran { result, .. } = &first
            && group.len() > 1
            && needs_each_alone(result, group)
        {
            let alone: Vec<Vec<&Submission>> = group.iter().map(|one| vec![*one]).collect();
            return self.settle_groups(spec, &alone, timeout);
        }
        let composing = composing(self.verifier, spec, group);
        let outcome = Checker::new(&composing, self.table).settle(group[0], first, timeout);
        group
            .iter()
            .map(|submission| Outcome {
                id: submission.id.clone(),
                ..outcome.clone()
            })
            .collect()
    }

    /// The proof formal's own tactics write for a property of `spec` that has no proof.
    #[must_use]
    pub fn attempt(&self, spec: &LeanSpec, id: &str) -> Option<String> {
        Composing {
            inner: self.verifier,
            spec,
            ids: vec![id],
        }
        .auto_tactic_attempt(&format!("theorem {id}.holds : {id} := by\n  sorry\n"))
    }

    /// The states that `file` lists under `id`, when the machine has at most
    /// [`formal_core::lean_spec::RANKED_STATES`] of them. For a liveness property they carry ranks,
    /// and there are none when a loop that avoids the goal meets each of its fairness conditions.
    #[must_use]
    pub fn ranking(&self, file: &str, id: &str, limit: Duration) -> Settled<Option<Ranking>> {
        let result = self.verifier.verify(file, Some(limit));
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        Settled {
            by_lean: result.success || answered(&result),
            found: read_ranking(id, &printed),
        }
    }

    /// How many actions, whatever their arguments, the invariant `name` provably survives.
    #[must_use]
    pub fn symbolic(&self, spec: &LeanSpec, name: &str) -> Settled<u32> {
        let layered = self.layered(spec, name);
        if layered.found > SYMBOLIC_STEPS {
            return layered;
        }
        let unrolled = self.unrolled(spec, name);
        Settled {
            found: layered.found.max(unrolled.found),
            by_lean: layered.by_lean && unrolled.by_lean,
        }
    }

    pub(crate) fn unrolled(&self, spec: &LeanSpec, name: &str) -> Settled<u32> {
        let mut survived = 0;
        for steps in 0..=SYMBOLIC_STEPS {
            let result = self.closing(&spec.symbolic(name, steps), Some(SYMBOLIC_TIMEOUT));
            if !result.success {
                return Settled {
                    found: survived,
                    by_lean: answered(&result),
                };
            }
            survived = steps;
        }
        Settled {
            found: survived,
            by_lean: true,
        }
    }

    /// The invariants that a step keeps together, after dropping those Lean rejects.
    #[must_use]
    pub fn kept<'s>(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        together: &dyn Fn(&[&str]) -> Option<Together<'s>>,
    ) -> Settled<Vec<String>> {
        let mut kept: Vec<String> = invariants.iter().map(ToString::to_string).collect();
        let mut starting = true;
        while !kept.is_empty() {
            if self.learning_stopped() {
                return Settled {
                    found: Vec::new(),
                    by_lean: false,
                };
            }
            let names: Vec<&str> = kept.iter().map(String::as_str).collect();
            let (search, end, result) = if let Some(proof) =
                (!starting).then(|| together(&names)).flatten()
            {
                self.confirming(&names, proof)
            } else {
                let search = if starting {
                    spec.starts(&names)
                } else {
                    spec.steps(&names)
                };
                let result = self.closing(&search.lean_code, Some(induction_timeout(names.len())));
                (search, u32::MAX, result)
            };
            let still = unbroken(&search, end, &result);
            if still.len() == kept.len() && !result.success {
                return Settled {
                    found: Vec::new(),
                    by_lean: answered(&result),
                };
            }
            if still.len() == kept.len() && !starting {
                break;
            }
            kept = still;
            starting = false;
        }
        Settled {
            found: kept,
            by_lean: true,
        }
    }

    fn confirming(&self, names: &[&str], proof: Together) -> (Search, u32, LeanResult) {
        let (code, result) = self.together(&proof);
        if result.success {
            self.kept_runs
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .insert(code, result.clone());
        }
        let lines = names
            .iter()
            .map(ToString::to_string)
            .zip(proof.proof.starts)
            .collect();
        let search = Search {
            lean_code: proof.proof.lean_code,
            lines,
        };
        (search, proof.proof.results, result)
    }

    /// The trace that Lean proves the invariant `name` breaks on. Nothing, and not by Lean, when
    /// `stop` ends the search.
    #[must_use]
    pub fn broken(
        &self,
        spec: &LeanSpec,
        name: &str,
        stop: &dyn Fn() -> bool,
    ) -> Settled<Option<Broken>> {
        let mut by_lean = true;
        for size in FINITE_SIZES {
            let Some(search) = spec.finite(name, size) else {
                break;
            };
            if stop() {
                by_lean = false;
                break;
            }
            let result = self
                .verifier
                .verify_until(&search, Some(FINITE_TIMEOUT), stop);
            let printed = result.printed();
            let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
            let read = read_finite(name, &printed);
            by_lean &= read.is_some() || answered(&result);
            let Some(Some(broken)) = read else {
                continue;
            };
            let proof = spec.refuted_by(name, &broken);
            let proved = self.verifier.verify(&proof, Some(FINITE_TIMEOUT));
            if proved.success {
                return Settled {
                    found: Some(broken),
                    by_lean: true,
                };
            }
            by_lean &= answered(&proved);
        }
        Settled {
            found: None,
            by_lean,
        }
    }

    /// Whether Lean proves that one of `invariants` does not hold in `state`.
    pub(crate) fn ruled_out(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        state: &str,
    ) -> Settled<bool> {
        let Some(file) = spec.ruled_out(invariants, state) else {
            return Settled {
                found: false,
                by_lean: true,
            };
        };
        let proved = self.verifier.verify(&file, Some(FINITE_TIMEOUT));
        Settled {
            found: proved.success,
            by_lean: proved.success || answered(&proved),
        }
    }

    /// What breaks each invariant in `open`: a run, or a step from a state close to a reachable one
    /// where all of `invariants` hold. Lean proves each of them. Nothing when the machine does not
    /// run as a native program.
    pub(crate) fn breaking(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        open: &[&str],
        until: Instant,
    ) -> Settled<Vec<(String, Breaking)>> {
        let input = format!("breaking {LEARN_SIZE}\n{}\n", open.join("\n"));
        let late = || Instant::now() > until;
        let run = |program: Option<String>| {
            (!late()).then_some(())?;
            self.verifier
                .compute(&program?, &input, LEARN_TIMEOUT, &late)
        };
        let ran = run(spec.program(invariants, Clauses::Plain))
            .or_else(|| run(spec.wider_program(invariants)));
        let mut by_lean = ran
            .as_ref()
            .map_or_else(|| !late(), |ran| ran.code == Some(0));
        let mut found: Vec<(String, Breaking)> = Vec::new();
        for (name, breaking) in ran.map_or_else(Vec::new, |ran| read_breaking(&ran.stdout)) {
            if found.iter().any(|(known, _)| *known == name) {
                continue;
            }
            let proof = match &breaking {
                Breaking::Run(broken) => Some(spec.refuted_by(&name, broken)),
                Breaking::Step(step) => spec.broken_by(invariants, &name, step),
            };
            let Some(proof) = proof else {
                continue;
            };
            if late() {
                by_lean = false;
                break;
            }
            let proved = self.verifier.verify(&proof, Some(FINITE_TIMEOUT));
            by_lean &= proved.success || answered(&proved);
            if proved.success {
                found.push((name, breaking));
            }
        }
        Settled { found, by_lean }
    }

    fn ask(&self, file: Option<String>) -> Settled<Vec<String>> {
        let Some(file) = file else {
            return Settled {
                found: Vec::new(),
                by_lean: true,
            };
        };
        let result = self.verifier.verify(&file, Some(LEARN_TIMEOUT));
        let printed = result.printed();
        let printed: Vec<&str> = printed.iter().map(String::as_str).collect();
        let found = read_learned(&printed);
        let by_lean = !found.is_empty() || result.success || answered(&result);
        Settled { found, by_lean }
    }

    fn layered(&self, spec: &LeanSpec, name: &str) -> Settled<u32> {
        let levels = self.ask(spec.levels(name, LEARN_SIZE));
        let mut by_lean = levels.by_lean;
        let mut deepest = 0;
        for size in CHOOSE_SIZES {
            let Some(clauses) = levels.found.first() else {
                break;
            };
            let found = self.ask(spec.layering(name, clauses, size));
            by_lean &= found.by_lean;
            let layers: Vec<Vec<String>> = found
                .found
                .iter()
                .map(|layer| layer.split(';').skip(1).map(str::to_string).collect())
                .collect();
            let steps = u32::try_from(layers.len())
                .unwrap_or_default()
                .saturating_sub(1);
            if steps <= deepest {
                continue;
            }
            let Some(proof) = spec.layered(name, &layers) else {
                continue;
            };
            let result = self.closing(&proof, Some(LEARN_TIMEOUT));
            if result.success {
                deepest = steps;
                break;
            }
            by_lean &= answered(&result);
        }
        Settled {
            found: deepest,
            by_lean,
        }
    }

    fn held(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        chosen: &[String],
        by_lean: &mut bool,
    ) -> Result<Settled<Vec<String>>, Vec<String>> {
        let Some((extended, _)) = spec.with_learned(chosen) else {
            return Err(Vec::new());
        };
        let names = learned_names(&extended, invariants, chosen);
        let together = |left: &[&str]| {
            if !invariants.iter().all(|name| left.contains(name)) {
                return None;
            }
            let clauses: Vec<String> = names
                .iter()
                .skip(invariants.len())
                .zip(chosen)
                .filter(|(name, _)| left.contains(name))
                .map(|(_, clause)| clause.clone())
                .collect();
            learned_together(spec, invariants, &clauses)
        };
        let kept = self.kept(&extended, &names, &together);
        *by_lean &= kept.by_lean;
        let holds = |name: &&str| kept.found.iter().any(|known| known == name);
        let found = names
            .iter()
            .skip(invariants.len())
            .zip(chosen)
            .filter(|(name, _)| holds(name))
            .map(|(_, clause)| clause.clone())
            .collect();
        if invariants.iter().all(holds) {
            Ok(Settled {
                found,
                by_lean: true,
            })
        } else {
            Err(found)
        }
    }

    /// The invariants formal learned that Lean proves together with `invariants`.
    #[must_use]
    pub fn learned(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        kind: Clauses,
    ) -> Settled<Vec<String>> {
        let key = format!("{}\n{}", invariants.join(" "), spec.key_source());
        let known = self
            .assumed
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .get(&key)
            .filter(|known| known.facts.by_lean || known.tried_again)
            .map(|known| known.facts.clone());
        if self.learning_stopped() {
            return Settled {
                found: Vec::new(),
                by_lean: false,
            };
        }
        let early = known
            .is_none()
            .then(|| spec.program(&learned_names(spec, invariants, &[]), kind))
            .flatten();
        let widen = kind == Clauses::Plain && !self.widened.swap(true, Ordering::Relaxed);
        let abandoned = AtomicBool::new(false);
        let proved = AtomicBool::new(false);
        thread::scope(|scope| {
            if let Some(program) = &early {
                scope.spawn(|| {
                    let stop = || abandoned.load(Ordering::Relaxed) || self.learning_stopped();
                    self.verifier.prepare(program, LEARN_TIMEOUT, &stop);
                });
            }
            let (handoff, waiting) = mpsc::channel::<String>();
            if widen {
                let proved = &proved;
                scope.spawn(move || {
                    let stop = || proved.load(Ordering::Relaxed) || self.learning_stopped();
                    for program in waiting {
                        self.verifier.prepare(&program, LEARN_TIMEOUT, &stop);
                    }
                });
            }
            let settled = self.learning(spec, invariants, kind, known, key, &|program, wide| {
                if program != early.as_deref() {
                    abandoned.store(true, Ordering::Relaxed);
                }
                if let Some(wide) = wide.filter(|_| widen) {
                    let _ = handoff.send(wide);
                }
            });
            abandoned.store(true, Ordering::Relaxed);
            proved.store(!settled.found.is_empty(), Ordering::Relaxed);
            settled
        })
    }

    fn learning(
        &self,
        spec: &LeanSpec,
        invariants: &[&str],
        kind: Clauses,
        known: Option<Settled<Vec<String>>>,
        key: String,
        chosen: &dyn Fn(Option<&str>, Option<String>),
    ) -> Settled<Vec<String>> {
        let none = |by_lean| Settled {
            found: Vec::new(),
            by_lean,
        };
        let mut by_lean = true;
        let assumed = if let Some(assumed) = known {
            by_lean &= assumed.by_lean;
            assumed.found
        } else {
            let history = self.ask(spec.history());
            by_lean &= history.by_lean;
            match self.held(spec, invariants, &history.found, &mut by_lean) {
                Ok(proved) => return proved,
                Err(assumed) => {
                    if !self.learning_stopped() {
                        let mut known = self.assumed.lock().unwrap_or_else(PoisonError::into_inner);
                        let tried_again = known.contains_key(&key);
                        let facts = Settled {
                            found: assumed.clone(),
                            by_lean,
                        };
                        known.insert(key, Assumed { facts, tried_again });
                    }
                    assumed
                }
            }
        };
        let extended = spec.with_learned(&assumed);
        let base = extended.as_ref().map_or(spec, |(extended, _)| extended);
        let goals = learned_names(base, invariants, &assumed);
        let program = base.program(&goals, kind);
        chosen(
            program.as_deref(),
            base.program(&goals, Clauses::Existential),
        );
        let stage = |stage: &str, size: u32, clauses: &str, file: &dyn Fn() -> Option<String>| {
            if self.learning_stopped() {
                return none(false);
            }
            program
                .as_ref()
                .and_then(|program| {
                    let input = format!("{stage} {size}\n{clauses}");
                    let stop = || self.learning_stopped();
                    let ran = self
                        .verifier
                        .compute(program, &input, LEARN_TIMEOUT, &stop)?;
                    (ran.timed_out || ran.code == Some(0)).then(|| Settled {
                        found: read_learned(&[&ran.stdout]),
                        by_lean: !ran.timed_out,
                    })
                })
                .unwrap_or_else(|| {
                    if self.learning_stopped() || kind == Clauses::Equal {
                        none(false)
                    } else {
                        self.ask(file())
                    }
                })
        };
        let learned = stage("candidates", LEARN_SIZE, "", &|| {
            base.candidates(&goals, LEARN_SIZE, kind)
        });
        let Some(clauses) = learned.found.first() else {
            return none(learned.by_lean && by_lean);
        };
        let checked = stage("surviving", LEARN_SIZE + 1, clauses, &|| {
            base.surviving(&goals, clauses, LEARN_SIZE + 1, kind)
        });
        let Some(clauses) = checked.found.first() else {
            return none(checked.by_lean && by_lean);
        };
        let sizes = if kind == Clauses::Equal {
            DEEP_SIZES
        } else {
            CHOOSE_SIZES
        };
        for size in sizes {
            let chosen = stage("choosing", size, clauses, &|| {
                base.choosing(&goals, clauses, size, kind)
            });
            by_lean &= chosen.by_lean;
            if chosen.found.is_empty() {
                continue;
            }
            let chosen: Vec<String> = chosen.found.into_iter().chain(assumed.clone()).collect();
            if let Ok(proved) = self.held(spec, invariants, &chosen, &mut by_lean) {
                return proved;
            }
        }
        none(by_lean)
    }

    /// Check one proof that proves each property in `ids`.
    #[must_use]
    pub fn prove_together(&self, together: &Together) -> Vec<Outcome> {
        let (_, result) = self.together(together);
        together
            .ids()
            .into_iter()
            .map(|id| self.to_outcome(id, &together.proof.lean_code, &result, true))
            .collect()
    }

    fn together(&self, together: &Together) -> (String, LeanResult) {
        let proof = &together.proof.lean_code;
        let from = together.proof.starts.len();
        let composed = together
            .spec
            .compose_all(&together.ids(), &blank_comments(proof));
        let kept = self
            .kept_runs
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .remove(&composed.lean_code);
        let result = refused(proof).or(kept).unwrap_or_else(|| {
            self.closing(
                &composed.lean_code,
                Some(together.limit.unwrap_or_else(|| induction_timeout(from))),
            )
            .map_lines(|line| composed.proof_line(line))
        });
        (composed.lean_code, result)
    }

    /// Check the proof [`Checker::attempt`] wrote for a property of `spec`.
    #[must_use]
    pub fn prove_against(
        &self,
        spec: &LeanSpec,
        id: &str,
        attempt: &str,
        timeout: Duration,
    ) -> Outcome {
        let composing = Composing {
            inner: self.verifier,
            spec,
            ids: vec![id],
        };
        let result = refused(attempt).unwrap_or_else(|| composing.verify(attempt, Some(timeout)));
        self.to_outcome(id, attempt, &result, true)
    }

    fn rechecked(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        let result = self.checked(lean_code, timeout);
        self.verifier.recheck(result, lean_code, None, timeout)
    }

    fn checked(&self, lean_code: &str, timeout: Option<Duration>) -> LeanResult {
        refused(lean_code)
            .unwrap_or_else(|| self.verifier.check(&blank_comments(lean_code), timeout))
    }

    /// Try the tactic chain, then Mathlib premise search, before paying for a retry.
    ///
    /// Nothing when neither closes the goal, in which case the caller's own verdict
    /// stands.
    #[must_use]
    pub fn recover(
        &self,
        entry_id: &str,
        proof_code: &str,
        started_at: Instant,
    ) -> Option<(String, LeanResult)> {
        if let Some(auto_code) = self.verifier.auto_tactic_attempt(proof_code) {
            log(
                Tag::Verify,
                &format!("{entry_id} trying auto-tactics before a retry..."),
            );
            let auto_result = self.checked(&auto_code, Some(AUTO_TACTIC_TIMEOUT));
            if auto_result.success {
                log(
                    Tag::Ok,
                    &format!(
                        "{entry_id} ✓ auto-proved ({})",
                        fmt_elapsed(started_at.elapsed())
                    ),
                );
                return Some((auto_code, auto_result));
            }
        }

        let search_code = as_premise_search(proof_code)?;
        log(
            Tag::Verify,
            &format!("{entry_id} searching Mathlib for a closing lemma..."),
        );
        let search_result = self.checked(&search_code, Some(PREMISE_SEARCH_TIMEOUT));
        let tactic = suggested_tactic(&search_result.output)?;

        // Store the concrete term rather than the search tactic: exact? is slow to
        // re-check and its answer can move with Mathlib.
        log(Tag::Lean, &format!("{entry_id} Mathlib suggests: {tactic}"));
        let final_code = replace_proof(proof_code, &tactic)?;
        let final_result = self.checked(&final_code, None);
        if final_result.success {
            log(
                Tag::Ok,
                &format!(
                    "{entry_id} ✓ proved by premise search ({})",
                    fmt_elapsed(started_at.elapsed())
                ),
            );
            return Some((final_code, final_result));
        }
        search_result
            .success
            .then_some((search_code, search_result))
    }

    fn to_outcome(
        &self,
        entry_id: &str,
        lean_code: &str,
        result: &LeanResult,
        recovered: bool,
    ) -> Outcome {
        let mut outcome = Outcome::rejected(entry_id, lean_code, "", "");
        outcome.checked = true;
        outcome.recovered = recovered;
        if result.success {
            outcome.status = Status::Verified;
            outcome.proved = result.proved.clone().unwrap_or_default();
            return outcome;
        }

        let Some(error) = result.first_error() else {
            // Lean exited without a diagnostic anyone can act on — a crash, a timeout,
            // a blown recursion limit. Saying "unknown error" and offering no hint left
            // the caller with nothing at all, so hand over whatever Lean did say.
            let lines = result.output.trim().lines().collect::<Vec<_>>();
            let tail = lines[lines.len().saturating_sub(OUTPUT_TAIL_LINES)..].join("\n");
            outcome.error = if tail.is_empty() {
                "Lean produced no output and no diagnostics".to_string()
            } else {
                tail
            };
            outcome.hint = NO_DIAGNOSTIC_HINT.to_string();
            return outcome;
        };

        let (line, col) = error.position();
        outcome.error = if error.data.is_empty() {
            "unknown error".to_string()
        } else {
            error.data.clone()
        };
        outcome.line = line;
        outcome.col = col;
        outcome.hint = result.hint_for_error(self.table);
        outcome
    }

    /// Check every submission, recovering the failures that need no model.
    ///
    /// Syntax is screened first so a malformed proof never costs a Mathlib import.
    /// Whatever survives is checked in a single Lean run; a batch that cannot be
    /// attributed falls back to one run per submission.
    #[must_use]
    pub fn check_batch(
        &self,
        submissions: &[Submission],
        timeout: Option<Duration>,
    ) -> Vec<Outcome> {
        let mut refusals: Vec<Outcome> = Vec::new();
        let mut pending: Vec<&Submission> = Vec::new();

        for submission in submissions {
            match screened(submission) {
                Some(refused) => refusals.push(refused),
                None => pending.push(submission),
            }
        }

        let batched = self
            .batch(&pending, timeout)
            .map(|results| self.verifier.recheck_batch(results, timeout));

        let mut outcomes: Vec<Outcome> = refusals;
        for submission in &pending {
            let started_at = Instant::now();
            let result = batched
                .iter()
                .flatten()
                .find(|(key, _)| key == &submission.id)
                .map_or_else(
                    || self.rechecked(&submission.lean_code, timeout),
                    |(_, result)| result.clone(),
                );
            outcomes.push(self.settled(submission, result, started_at, timeout));
        }

        in_order(&mut outcomes, submissions);
        outcomes
    }

    fn first(&self, submission: &Submission, timeout: Option<Duration>) -> First {
        if let Some(refused) = screened(submission) {
            return First::Refused(refused);
        }
        let started_at = Instant::now();
        let result = self.rechecked(&submission.lean_code, timeout);
        First::Ran {
            result,
            took: started_at.elapsed(),
        }
    }

    fn settle(&self, submission: &Submission, first: First, timeout: Option<Duration>) -> Outcome {
        match first {
            First::Refused(refused) => refused,
            First::Ran { result, took } => {
                let started_at = Instant::now()
                    .checked_sub(took)
                    .unwrap_or_else(Instant::now);
                self.settled(submission, result, started_at, timeout)
            }
        }
    }

    fn settled(
        &self,
        submission: &Submission,
        mut result: LeanResult,
        started_at: Instant,
        timeout: Option<Duration>,
    ) -> Outcome {
        let mut lean_code = submission.lean_code.clone();
        let mut recovered = false;
        if !result.success
            && let Some((code, recovered_result)) =
                self.recover(&submission.id, &lean_code, started_at)
        {
            let again = self
                .verifier
                .recheck(recovered_result, &code, None, timeout);
            if again.success {
                (lean_code, result, recovered) = (code, again, true);
            }
        }
        let result = confirmed(result, &lean_code);
        self.to_outcome(&submission.id, &lean_code, &result, recovered)
    }

    fn batch(
        &self,
        pending: &[&Submission],
        timeout: Option<Duration>,
    ) -> Option<Vec<(String, LeanResult)>> {
        if pending.len() <= 1 {
            return None;
        }
        log(
            Tag::Lean,
            &format!("Checking {} proofs in one Lean run...", pending.len()),
        );
        let mut entries: Vec<BatchEntry> = pending
            .iter()
            .map(|submission| {
                BatchEntry::new(&submission.id, blank_comments(&submission.lean_code))
            })
            .collect();
        let attributed = self.verifier.verify_batch(&mut entries, timeout);
        if attributed.is_none() {
            log(
                Tag::Lean,
                "Batch could not be attributed — verifying individually",
            );
        }
        attributed
    }
}
