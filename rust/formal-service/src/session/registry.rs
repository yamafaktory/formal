//! The open sessions, and how a spec or a request opens one.

use std::{
    collections::HashMap,
    sync::{
        Arc,
        Mutex,
        OnceLock,
    },
    time::{
        Duration,
        Instant,
    },
};

use formal_core::{
    lean_spec::{
        Evaluated,
        LeanSpec,
        Refutation,
    },
    property::{
        PropertyResult,
        PropertySpec,
    },
};
use formal_lean::{
    env::Env,
    lanes::in_parallel,
    logger::{
        Tag,
        log,
    },
    verifier::check_syntax,
};
use uuid::Uuid;

use super::{
    CacheHit,
    Session,
    accepted::accepted,
    compare::CompareError,
    evaluate::{
        answer,
        separate,
    },
    induct::{
        NotInductive,
        induct,
    },
    mutants::mutate,
    search::{
        Found,
        Unsearched,
        search,
    },
    walk::{
        Walked,
        explore,
    },
};
use crate::{
    cache::ProofCache,
    checker::Verifier,
};

/// How long an idle session survives, and the least it can be set to.
const DEFAULT_TTL: Duration = Duration::from_hours(1);

/// The floor `SESSION_TTL_MINUTES` is clamped to.
const MINIMUM_TTL: Duration = Duration::from_mins(1);

#[derive(Default)]
struct Checked {
    evaluated: Vec<Evaluated>,
    refuted: Vec<Refutation>,
    vacuous: Vec<String>,
    unsearched: Vec<Unsearched>,
    not_inductive: Vec<NotInductive>,
    inductive_together: Vec<String>,
    walked: Walked,
}

/// The verified result the cache holds for `id` under `key`. When the proof names a property
/// whose body `key` leaves out, the result holds only under the key that covers that body, and
/// only when the proof found there has that key too.
pub(super) fn cached_proof(
    cache: &ProofCache,
    lean_spec: Option<&LeanSpec>,
    id: &str,
    key: &str,
) -> Option<PropertyResult> {
    let verified = |key: &str| {
        cache
            .load_trusted::<PropertyResult>(key)
            .filter(|cached| cached.verified && check_syntax(&cached.lean_code).0)
    };
    let cached = verified(key)?;
    let Some(spec) = lean_spec else {
        return Some(cached);
    };
    let proved = spec.proved_key(id, &cached.lean_code);
    if proved == key {
        return Some(cached);
    }
    verified(&proved).filter(|found| spec.proved_key(id, &found.lean_code) == proved)
}

/// Give `spec` the declarations Lean reads in it under the imports of `proof`, from the cache or
/// from one Lean run. A run that fails gives none, so that each key under those imports covers
/// the whole spec.
pub(super) fn ranged<V: Verifier>(
    verifier: &V,
    cache: &ProofCache,
    spec: &mut LeanSpec,
    proof: &str,
) {
    if !spec.needs_ranges(proof) {
        return;
    }
    let key = spec.ranges_key(proof);
    let Printed { printed } = cache.load(&key).unwrap_or_else(|| {
        let result = verifier.verify(&spec.ranges(proof), None);
        if !result.success {
            return Printed::default();
        }
        let printed = Printed {
            printed: result.printed(),
        };
        cache.save(&key, &printed);
        printed
    });
    let printed: Vec<&str> = printed.iter().flat_map(|message| message.lines()).collect();
    spec.add_ranges(proof, &printed);
}

#[derive(Default, serde::Deserialize, serde::Serialize)]
struct Printed {
    printed: Vec<String>,
}

/// The open sessions.
///
/// The lock covers the registry only — never a Lean run, which is slow and
/// belongs to exactly one session anyway. That is why a session comes back
/// wrapped rather than copied: the caller holds it for as long as its own check
/// takes, and nobody else waits on the registry meanwhile.
#[derive(Debug)]
pub struct Sessions {
    ttl: Duration,
    pub(super) open: Mutex<HashMap<String, Arc<Mutex<Session>>>>,
}

impl Sessions {
    /// A registry whose sessions expire after `ttl`.
    #[must_use]
    pub fn new(ttl: Duration) -> Self {
        Self {
            ttl: ttl.max(MINIMUM_TTL),
            open: Mutex::new(HashMap::new()),
        }
    }

    /// The registry this process would use, `SESSION_TTL_MINUTES` included.
    #[must_use]
    pub fn from_env() -> Self {
        Self::resolve(&Env::process())
    }

    /// The same, from configuration that was collected rather than read.
    #[must_use]
    pub fn resolve(env: &Env) -> Self {
        Self::new(
            env.number("SESSION_TTL_MINUTES")
                .map_or(DEFAULT_TTL, Duration::from_mins),
        )
    }

    /// How long an idle session lasts.
    #[must_use]
    pub fn ttl(&self) -> Duration {
        self.ttl
    }

    /// Open a session, settling whatever the proof cache already knows.
    ///
    /// `stale` names properties whose source has changed since they were written
    /// down. They are reported rather than registered: proving a property against
    /// code it no longer describes produces a true theorem about nothing.
    pub fn open(
        &self,
        cache: &ProofCache,
        specs: Vec<PropertySpec>,
        stale: Vec<String>,
    ) -> Arc<Mutex<Session>> {
        self.open_as(Uuid::new_v4().simple().to_string(), cache, specs, stale)
    }

    /// Open a session on a Lean spec, with one property per `def … : Prop` in it.
    ///
    /// Lean evaluates the inputs of each function the spec compares, and
    /// searches each property for a counterexample, unless the cache already
    /// holds the answer.
    ///
    /// # Errors
    ///
    /// [`CompareError::NoMathlib`] when the spec imports Mathlib and it is not installed,
    /// [`CompareError::Rejected`] when Lean rejects the spec even after `import Mathlib`,
    /// [`CompareError::Evaluation`] when Lean did not print the spec's answers, and
    /// [`CompareError::Unrun`] when formal could not run Lean.
    pub fn open_spec<V: Verifier>(
        &self,
        verifier: &V,
        cache: &ProofCache,
        spec: LeanSpec,
    ) -> Result<Arc<Mutex<Session>>, CompareError> {
        self.open_lean(verifier, cache, spec, false)
    }

    /// The same, with advice on how much the spec pins its compared functions down.
    ///
    /// # Errors
    ///
    /// The ones of [`Sessions::open_spec`].
    pub fn open_weighed<V: Verifier>(
        &self,
        verifier: &V,
        cache: &ProofCache,
        spec: LeanSpec,
    ) -> Result<Arc<Mutex<Session>>, CompareError> {
        self.open_lean(verifier, cache, spec, true)
    }

    fn open_lean<V: Verifier>(
        &self,
        verifier: &V,
        cache: &ProofCache,
        spec: LeanSpec,
        weighs: bool,
    ) -> Result<Arc<Mutex<Session>>, CompareError> {
        if let Some(module) = verifier.missing_import(&spec.source) {
            return Err(CompareError::NoMathlib(module));
        }
        accepted(verifier, cache, &spec)?;
        let mut spec = spec;
        ranged(verifier, cache, &mut spec, "");
        for id in spec.properties.clone() {
            if let Some(cached) = cache.load_trusted::<PropertyResult>(&spec.key(&id)) {
                ranged(verifier, cache, &mut spec, &cached.lean_code);
            }
        }
        let answered = answer(verifier, cache, &mut spec)?;
        let (evaluated, walked, found, mutation) = (
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
            OnceLock::new(),
        );
        let runs: [&(dyn Fn() + Sync); 4] = [
            &|| {
                evaluated.get_or_init(|| separate(verifier, cache, &spec, &answered));
            },
            &|| {
                walked.get_or_init(|| explore(verifier, cache, &spec));
            },
            &|| {
                found.get_or_init(|| search(verifier, cache, &spec));
            },
            &|| {
                mutation.get_or_init(|| weighs.then(|| mutate(verifier, cache, &spec)).flatten());
            },
        ];
        in_parallel(&runs, verifier.lanes(), |run| run());
        let ran = "each run fills its cell";
        let evaluated = evaluated.into_inner().expect(ran);
        let mut walked = walked.into_inner().expect(ran);
        let mutation = mutation.into_inner().expect(ran);
        let falsified = std::mem::take(&mut walked.refuted);
        let Found {
            refuted: searched,
            vacuous,
            unsearched,
        } = found.into_inner().expect(ran);
        let searched: Vec<Refutation> = searched
            .into_iter()
            .filter(|found| falsified.iter().all(|known| known.id != found.id))
            .collect();
        let refuted: Vec<Refutation> = falsified.into_iter().chain(searched).collect();
        let vacuous: Vec<String> = vacuous
            .into_iter()
            .filter(|id| refuted.iter().all(|known| known.id != *id))
            .filter(|id| walked.bounded.iter().all(|held| held.id != *id))
            .collect();
        let unsearched: Vec<Unsearched> = unsearched
            .into_iter()
            .filter(|lost| refuted.iter().all(|known| known.id != lost.id))
            .collect();
        let (not_inductive, inductive_together) =
            induct(verifier, cache, &spec, &walked.bounded, &refuted);
        let keys = spec
            .properties
            .iter()
            .map(|id| (id.clone(), spec.key(id)))
            .collect();
        let session = self.register(
            Uuid::new_v4().simple().to_string(),
            cache,
            spec.property_specs(),
            keys,
            Vec::new(),
            Some((
                spec,
                Checked {
                    evaluated,
                    refuted,
                    vacuous,
                    unsearched,
                    not_inductive,
                    inductive_together,
                    walked,
                },
            )),
        );
        if let Ok(mut session) = session.lock() {
            session.weigh(verifier, cache, mutation);
        }
        Ok(session)
    }

    /// The same, under an id chosen by the caller rather than generated.
    pub fn open_as(
        &self,
        id: String,
        cache: &ProofCache,
        specs: Vec<PropertySpec>,
        stale: Vec<String>,
    ) -> Arc<Mutex<Session>> {
        let keys = specs
            .iter()
            .map(|spec| (spec.id.clone(), spec.cache_key()))
            .collect();
        self.register(id, cache, specs, keys, stale, None)
    }

    fn register(
        &self,
        id: String,
        cache: &ProofCache,
        specs: Vec<PropertySpec>,
        keys: HashMap<String, String>,
        stale: Vec<String>,
        spec: Option<(LeanSpec, Checked)>,
    ) -> Arc<Mutex<Session>> {
        self.evict_expired();
        let (lean_spec, checked) = spec.map_or_else(
            || (None, Checked::default()),
            |(spec, checked)| (Some(spec), checked),
        );
        let Checked {
            evaluated,
            refuted,
            vacuous,
            unsearched,
            not_inductive,
            inductive_together,
            walked,
        } = checked;

        let mut session = Session {
            id,
            created_at: Instant::now(),
            keys,
            specs,
            verified: HashMap::new(),
            attempts: HashMap::new(),
            hits: HashMap::new(),
            stale,
            recovered: Vec::new(),
            lean_spec,
            evaluated,
            refuted,
            vacuous,
            unsearched,
            bounded: walked.bounded,
            not_inductive,
            measures: Vec::new(),
            inductive_together,
            idle: walked.idle,
            reached: walked.reached,
            unreached: walked.unreached,
            stopped: walked.stopped,
            dead_ends: Vec::new(),
            symbolic: Vec::new(),
            learned: Vec::new(),
            too_few: Vec::new(),
            too_weak: Vec::new(),
            lints: Vec::new(),
            paired: Vec::new(),
        };

        for spec in session.specs.clone() {
            let Some(key) = session.keys.get(&spec.id) else {
                continue;
            };
            let Some(cached) = cached_proof(cache, session.lean_spec.as_ref(), &spec.id, key)
            else {
                continue;
            };
            session.verified.insert(spec.id.clone(), cached.lean_code);
            session.hits.insert(
                spec.id.clone(),
                CacheHit {
                    id: spec.id.clone(),
                    description: cached.description,
                    kind: cached.kind,
                    assumptions: cached.assumptions,
                },
            );
            log(
                Tag::Cache,
                &format!("{} cache hit — no proof needed", spec.id),
            );
        }

        log(
            Tag::Session,
            &format!(
                "{} opened — {} cached, {} to prove",
                &session.id[..8.min(session.id.len())],
                session.cached_ids().len(),
                session.work_ids().len()
            ),
        );

        let id = session.id.clone();
        let handle = Arc::new(Mutex::new(session));
        self.registry().insert(id, Arc::clone(&handle));
        handle
    }

    /// The session under `id`, if it is still open.
    #[must_use]
    pub fn get(&self, id: &str) -> Option<Arc<Mutex<Session>>> {
        self.evict_expired();
        self.registry().get(id).map(Arc::clone)
    }

    /// Close a session, reporting whether there was one to close.
    pub fn close(&self, id: &str) -> bool {
        self.registry().remove(id).is_some()
    }

    /// How many sessions are open.
    #[must_use]
    pub fn len(&self) -> usize {
        self.registry().len()
    }

    /// Whether nothing is open.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn registry(&self) -> std::sync::MutexGuard<'_, HashMap<String, Arc<Mutex<Session>>>> {
        self.open
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    fn evict_expired(&self) {
        let ttl = self.ttl;
        self.registry().retain(|_, session| {
            session
                .lock()
                .is_ok_and(|session| session.created_at.elapsed() < ttl)
        });
    }
}

impl Default for Sessions {
    fn default() -> Self {
        Self::new(DEFAULT_TTL)
    }
}

#[cfg(test)]
mod tests {

    use tempfile::TempDir;

    use super::{
        super::testing::Failing,
        *,
    };

    fn ranges_asked(source: &str) -> usize {
        let dir = TempDir::new().expect("a temporary directory");
        let path = dir.path().join("P.lean");
        std::fs::write(&path, source).expect("writable");
        let mut spec = LeanSpec::load(&path.to_string_lossy()).expect("it loads");
        let cache = ProofCache::new(dir.path().join("cache"), Duration::from_hours(1), || {
            Some("Lean".to_string())
        });
        let failing = Failing::default();
        ranged(&failing, &cache, &mut spec, "");
        ranged(&failing, &cache, &mut spec, "import Std\n");
        failing.asked.load(std::sync::atomic::Ordering::Relaxed)
    }

    #[test]
    fn a_spec_with_one_property_asks_lean_for_no_ranges() {
        let one = "namespace P\n\ndef a : Prop := True\n\nend P\n";
        let two = "namespace P\n\ndef a : Prop := True\n\ndef b : Prop := True\n\nend P\n";
        assert_eq!(ranges_asked(one), 0);
        assert_eq!(ranges_asked(two), 2);
    }
}
