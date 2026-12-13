//! Disk-backed cache for verified Lean theorem results.
//!
//! Only successful results are kept — a failure is always retried. Nothing here
//! may change a verdict: a write that cannot happen is a proof that costs a Lean
//! run next time, and that is all.
//!
//! What identifies an entry lives in `formal_core::proof_cache`, and is frozen by
//! a fixture. This is only where the bytes go.

use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
    sync::{
        Arc,
        OnceLock,
    },
    time::{
        Duration,
        SystemTime,
    },
};

use formal_core::proof_cache::sha256_hex;
use formal_lean::{
    audit,
    env::Env,
    logger::{
        Tag,
        log,
    },
    paths::Paths,
};
use serde::{
    Serialize,
    de::DeserializeOwned,
};

/// How long an entry survives without being rewritten.
const DEFAULT_TTL: Duration = Duration::from_hours(24 * 7);

/// Marks an entry accepted after Lean audited the axioms its proof rests on. Its value names
/// the audit, and for a pinned cache the Lean and the packages the answer came from.
///
/// Entries saved before the audit are not trusted: one of them may be a proof
/// that `#exit` or an axiom let through, and nothing in the entry says which.
const AUDITED: &str = "axioms_audited";

const TRUSTED: &str = "trusted";

/// What names the Lean and the packages an answer comes from, or nothing when they cannot be
/// named yet.
type Identity = Arc<dyn Fn() -> Option<String> + Send + Sync>;

/// Where accepted proofs are kept, and for how long.
///
/// An entry holds only under the Lean and the packages that gave it. A cache that cannot name
/// them keeps nothing, and asks again on its next load or save.
#[derive(Clone)]
pub struct ProofCache {
    dir: PathBuf,
    ttl: Duration,
    lean: Identity,
    stamp: Arc<OnceLock<String>>,
}

impl std::fmt::Debug for ProofCache {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ProofCache")
            .field("dir", &self.dir)
            .field("ttl", &self.ttl)
            .field("stamp", &self.stamp.get())
            .finish_non_exhaustive()
    }
}

impl ProofCache {
    /// A cache in a stated directory with a stated lifetime, for the Lean that `lean` names.
    #[must_use]
    pub fn new(
        dir: PathBuf,
        ttl: Duration,
        lean: impl Fn() -> Option<String> + Send + Sync + 'static,
    ) -> Self {
        Self {
            dir,
            ttl,
            lean: Arc::new(lean),
            stamp: Arc::default(),
        }
    }

    /// The cache this process would use, `PROOF_CACHE_TTL_DAYS` included.
    #[must_use]
    pub fn resolve(
        env: &Env,
        paths: &Paths,
        lean: impl Fn() -> Option<String> + Send + Sync + 'static,
    ) -> Self {
        let ttl = env
            .number::<u64>("PROOF_CACHE_TTL_DAYS")
            .map_or(DEFAULT_TTL, |days| Duration::from_hours(days * 24));
        Self::new(paths.proof_cache_dir.clone(), ttl, lean)
    }

    fn stamp(&self) -> Option<String> {
        if let Some(stamp) = self.stamp.get() {
            return Some(stamp.clone());
        }
        let stamp = sha256_hex(&format!("{}{}", audit::module_digest(), (self.lean)()?));
        Some(self.stamp.get_or_init(|| stamp).clone())
    }

    /// Where the entry for `key` would be.
    #[must_use]
    pub fn path(&self, key: &str) -> PathBuf {
        self.dir.join(format!("{key}.json"))
    }

    /// What was proved under `key`, if anything still is.
    ///
    /// An entry that will not parse is not an entry. It is left on disk to be
    /// overwritten or evicted rather than deleted here, because a read has no
    /// business changing what is stored.
    #[must_use]
    pub fn load<T: DeserializeOwned>(&self, key: &str) -> Option<T> {
        self.stamped(key, false)
    }

    /// What was proved under `key`, if formal trusts it: a second Lean that ran none of its
    /// code confirmed it, or formal wrote it from the spec alone.
    #[must_use]
    pub fn load_trusted<T: DeserializeOwned>(&self, key: &str) -> Option<T> {
        self.stamped(key, true)
    }

    fn stamped<T: DeserializeOwned>(&self, key: &str, trusted: bool) -> Option<T> {
        let text = fs::read_to_string(self.path(key)).ok()?;
        let mut entry: serde_json::Value = serde_json::from_str(&text).ok()?;
        let fields = entry.as_object_mut()?;
        let audited = fields.remove(AUDITED);
        let stamp = fields.remove(TRUSTED);
        let want = self.stamp()?;
        if audited.as_ref().and_then(serde_json::Value::as_str) != Some(want.as_str()) {
            return None;
        }
        if trusted && stamp != Some(serde_json::Value::String(audit::check_digest())) {
            return None;
        }
        serde_json::from_value(entry).ok()
    }

    /// Record what Lean accepted, or carry on if that is not possible.
    ///
    /// The cache is an optimisation and never changes a verdict, so every failure
    /// here is reported and swallowed.
    pub fn save<T: Serialize>(&self, key: &str, result: &T) {
        self.save_stamped(key, result, false);
    }

    /// Record a proof that formal trusts: a second Lean that ran none of its code confirmed
    /// it, or formal wrote it from the spec alone.
    pub fn save_trusted<T: Serialize>(&self, key: &str, result: &T) {
        self.save_stamped(key, result, true);
    }

    fn save_stamped<T: Serialize>(&self, key: &str, result: &T, trusted: bool) {
        if let Err(e) = self.try_save(key, result, trusted) {
            log(
                Tag::Cache,
                &format!("could not write {}… — {e}", short(key)),
            );
        }
    }

    fn try_save<T: Serialize>(&self, key: &str, result: &T, trusted: bool) -> std::io::Result<()> {
        let Some(stamp) = self.stamp() else {
            return Ok(());
        };
        fs::create_dir_all(&self.dir)?;
        let mut entry = serde_json::to_value(result).map_err(std::io::Error::other)?;
        if let Some(fields) = entry.as_object_mut() {
            fields.insert(AUDITED.to_string(), serde_json::Value::String(stamp));
            if trusted {
                fields.insert(
                    TRUSTED.to_string(),
                    serde_json::Value::String(audit::check_digest()),
                );
            }
        }
        let text = serde_json::to_string_pretty(&entry).map_err(std::io::Error::other)?;
        fs::write(self.path(key), text)?;
        self.evict_expired();
        Ok(())
    }

    /// Delete entries older than the lifetime.
    ///
    /// Runs after a successful write, so the entry just made always survives it.
    pub fn evict_expired(&self) {
        let Ok(entries) = fs::read_dir(&self.dir) else {
            return;
        };
        let Some(cutoff) = SystemTime::now().checked_sub(self.ttl) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().is_none_or(|extension| extension != "json") {
                continue;
            }
            if entry
                .metadata()
                .and_then(|meta| meta.modified())
                .is_ok_and(|at| at < cutoff)
            {
                let _ = fs::remove_file(&path);
            }
        }
    }
}

/// As much of a key as is worth putting in a log line.
fn short(key: &str) -> &str {
    let end = key
        .char_indices()
        .nth(12)
        .map_or(key.len(), |(index, _)| index);
    &key[..end]
}

/// Whether `dir` is a directory something could be written into.
#[must_use]
pub fn is_writable(dir: &Path) -> bool {
    dir.is_dir() && !fs::metadata(dir).is_ok_and(|meta| meta.permissions().readonly())
}

#[cfg(test)]
mod tests {
    use std::fs::File;

    use formal_core::property::PropertyResult;
    use tempfile::TempDir;

    use super::*;

    fn result(property_id: &str) -> PropertyResult {
        PropertyResult {
            property_id: property_id.to_string(),
            description: "the result is never empty".to_string(),
            kind: "bound".to_string(),
            function: "f".to_string(),
            verified: true,
            lean_code: "theorem t : True := trivial".to_string(),
            lean_output: String::new(),
            retries: 0,
            status: "verified".to_string(),
            fidelity: "unchecked".to_string(),
            ..PropertyResult::default()
        }
    }

    fn cache(dir: &TempDir) -> ProofCache {
        ProofCache::new(dir.path().join("cache"), DEFAULT_TTL, || {
            Some("Lean".to_string())
        })
    }

    fn age(path: &Path, days: u64) {
        let stamp = SystemTime::now() - Duration::from_hours(days * 24);
        File::options()
            .write(true)
            .open(path)
            .expect("the entry opens")
            .set_modified(stamp)
            .expect("the timestamp is settable");
    }

    #[test]
    fn only_a_proof_saved_as_trusted_comes_back_as_trusted() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        cache.save("old", &result("p1"));
        cache.save_trusted("new", &result("p2"));
        assert_eq!(cache.load_trusted::<PropertyResult>("old"), None);
        assert_eq!(
            cache.load_trusted::<PropertyResult>("new"),
            Some(result("p2"))
        );
        assert_eq!(cache.load::<PropertyResult>("new"), Some(result("p2")));
    }

    #[test]
    fn an_entry_trusted_by_another_second_check_is_checked_again() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        cache.save_trusted("abc", &result("p1"));
        let path = cache.path("abc");
        let text = std::fs::read_to_string(&path).expect("the entry was written");
        let other = text.replace(&audit::check_digest(), "an older digest");
        std::fs::write(&path, other).expect("writable");
        assert_eq!(cache.load_trusted::<PropertyResult>("abc"), None);
    }

    #[test]
    fn what_was_saved_comes_back() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        cache.save("abc", &result("p1"));
        let loaded = cache
            .load::<PropertyResult>("abc")
            .expect("the entry is there");
        assert_eq!(loaded.property_id, "p1");
        assert!(loaded.verified);
    }

    #[test]
    fn an_entry_saved_before_the_axiom_audit_is_nothing() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        fs::create_dir_all(&cache.dir).expect("the directory is creatable");
        let unaudited = serde_json::to_string(&result("p1")).expect("serialisable");
        fs::write(cache.path("old"), unaudited).expect("the file is writable");
        assert_eq!(cache.load::<PropertyResult>("old"), None);
    }

    #[test]
    fn an_entry_an_older_audit_accepted_is_nothing() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        fs::create_dir_all(&cache.dir).expect("the directory is creatable");
        let mut entry = serde_json::to_value(result("p1")).expect("serialisable");
        entry["axioms_audited"] = serde_json::Value::Bool(true);
        fs::write(cache.path("old"), entry.to_string()).expect("the file is writable");
        assert_eq!(cache.load::<PropertyResult>("old"), None);
    }

    #[test]
    fn a_key_nobody_saved_is_nothing() {
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(cache(&dir).load::<PropertyResult>("nonexistent"), None);
    }

    #[test]
    fn an_entry_that_will_not_parse_is_nothing() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        fs::create_dir_all(&cache.dir).expect("the directory is creatable");
        fs::write(cache.path("bad"), "not valid json{{{").expect("the file is writable");
        assert_eq!(cache.load::<PropertyResult>("bad"), None);
    }

    #[test]
    fn a_loaded_entry_is_not_yet_marked_as_cached() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        cache.save("abc", &result("p1"));
        assert!(
            !cache
                .load::<PropertyResult>("abc")
                .expect("the entry is there")
                .cached,
            "the caller marks it, so that a saved result and a served one differ"
        );
    }

    #[test]
    fn the_modelling_survives_the_round_trip() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        cache.save(
            "abc",
            &PropertyResult {
                preconditions: vec!["n > 0".to_string()],
                assumptions: vec!["floats as rationals".to_string()],
                ..result("p1")
            },
        );
        let loaded = cache
            .load::<PropertyResult>("abc")
            .expect("the entry is there");
        assert_eq!(loaded.preconditions, ["n > 0"]);
        assert_eq!(loaded.assumptions, ["floats as rationals"]);
    }

    #[test]
    fn an_entry_past_its_lifetime_is_evicted_by_the_next_write() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        cache.save("old", &result("p1"));
        age(&cache.path("old"), 8);
        cache.save("new", &result("p2"));
        assert!(!cache.path("old").exists());
        assert!(cache.path("new").exists());
    }

    #[test]
    fn a_longer_lifetime_keeps_the_same_entry() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = ProofCache::new(
            dir.path().join("cache"),
            Duration::from_hours(365 * 24),
            || Some("Lean".to_string()),
        );
        cache.save("old", &result("p1"));
        age(&cache.path("old"), 8);
        cache.save("new", &result("p2"));
        assert!(cache.path("old").exists());
    }

    #[test]
    fn rewriting_an_entry_renews_it() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        cache.save("abc", &result("p1"));
        age(&cache.path("abc"), 8);
        cache.save("abc", &result("p1"));
        assert!(
            cache.path("abc").exists(),
            "the write happens before the eviction"
        );
    }

    #[test]
    fn nothing_else_in_the_directory_is_evicted() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        cache.save("abc", &result("p1"));
        let bystander = cache.dir.join("notes.txt");
        fs::write(&bystander, "keep me").expect("the file is writable");
        age(&bystander, 400);
        cache.save("def", &result("p2"));
        assert!(bystander.exists());
    }

    #[test]
    fn a_directory_that_cannot_be_written_is_not_an_error_anyone_sees() {
        let dir = TempDir::new().expect("a temporary directory");
        let locked = dir.path().join("locked");
        fs::create_dir(&locked).expect("the directory is creatable");
        let mut permissions = fs::metadata(&locked).expect("it exists").permissions();
        permissions.set_readonly(true);
        fs::set_permissions(&locked, permissions).expect("the mode is settable");

        ProofCache::new(locked.join("cache"), DEFAULT_TTL, || {
            Some("Lean".to_string())
        })
        .save("abc", &result("p1"));
    }

    #[test]
    fn an_entry_that_cannot_be_overwritten_is_not_an_error_anyone_sees() {
        let dir = TempDir::new().expect("a temporary directory");
        let cache = cache(&dir);
        fs::create_dir_all(&cache.dir).expect("the directory is creatable");
        fs::create_dir(cache.path("abc")).expect("something is in the way");

        cache.save("abc", &result("p1"));
        assert_eq!(cache.load::<PropertyResult>("abc"), None);
    }

    #[test]
    fn a_stated_lifetime_is_read_in_days() {
        let paths = formal_lean::paths::Paths::under(PathBuf::from("/srv/formal"));
        let cache = ProofCache::resolve(
            &Env::from_pairs([("PROOF_CACHE_TTL_DAYS", "3")]),
            &paths,
            || Some("Lean".to_string()),
        );
        assert_eq!(cache.ttl, Duration::from_hours(3 * 24));
        assert_eq!(cache.dir, Path::new("/srv/formal/results/cache"));
    }

    #[test]
    fn a_lifetime_that_is_not_a_number_leaves_the_default() {
        let paths = formal_lean::paths::Paths::under(PathBuf::from("/srv/formal"));
        let cache = ProofCache::resolve(
            &Env::from_pairs([("PROOF_CACHE_TTL_DAYS", "a while")]),
            &paths,
            || Some("Lean".to_string()),
        );
        assert_eq!(cache.ttl, DEFAULT_TTL);
    }

    #[test]
    fn an_entry_saved_under_another_lean_is_nothing() {
        let dir = TempDir::new().expect("a temporary directory");
        let named = |identity: &'static str| {
            ProofCache::new(dir.path().join("cache"), DEFAULT_TTL, move || {
                Some(identity.to_string())
            })
        };
        named("Lean 4.35.0, mathlib v4.35.0").save_trusted("abc", &result("p1"));
        assert_eq!(
            named("Lean 4.35.0, mathlib v4.35.0").load_trusted::<PropertyResult>("abc"),
            Some(result("p1"))
        );
        for other in [
            "Lean 4.36.0, mathlib v4.35.0",
            "Lean 4.35.0, mathlib v4.36.0",
        ] {
            assert_eq!(named(other).load::<PropertyResult>("abc"), None, "{other}");
        }
    }

    #[test]
    fn a_cache_keeps_nothing_until_it_can_name_its_lean() {
        let dir = TempDir::new().expect("a temporary directory");
        let answers = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let cache = {
            let answers = Arc::clone(&answers);
            ProofCache::new(dir.path().join("cache"), DEFAULT_TTL, move || {
                answers
                    .load(std::sync::atomic::Ordering::SeqCst)
                    .then(|| "Lean".to_string())
            })
        };
        cache.save_trusted("abc", &result("p1"));
        assert!(!cache.path("abc").exists());
        answers.store(true, std::sync::atomic::Ordering::SeqCst);
        cache.save_trusted("abc", &result("p1"));
        assert_eq!(
            cache.load_trusted::<PropertyResult>("abc"),
            Some(result("p1"))
        );
    }

    #[test]
    fn a_short_key_is_not_cut_mid_character() {
        assert_eq!(short("abc"), "abc");
        assert_eq!(short("0123456789abcdef"), "0123456789ab");
    }
}
