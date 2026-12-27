//! What a session remembers between two runs.

use std::time::{
    Duration,
    SystemTime,
    UNIX_EPOCH,
};

use formal_core::{
    lean_spec::LeanSpec,
    proof_cache::sha256_hex,
};

use crate::{
    cache::ProofCache,
    checker::{
        Checker,
        Settled,
        Verifier,
    },
};

const UNSETTLED_FOR: Duration = Duration::from_hours(1);

#[derive(serde::Deserialize, serde::Serialize)]
pub(super) struct Remembered<T> {
    pub(super) found: T,
    pub(super) until: Option<u64>,
}

pub(super) fn now() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| since.as_secs())
}

pub(super) fn unsettled(cache: &ProofCache, key: &str) {
    let entry = Remembered {
        found: Vec::<String>::new(),
        until: Some(now() + UNSETTLED_FOR.as_secs()),
    };
    cache.save(key, &entry);
}

pub(super) fn fresh<T: serde::de::DeserializeOwned>(cache: &ProofCache, key: &str) -> Option<T> {
    cache
        .load::<Remembered<T>>(key)
        .filter(|known| known.until.is_none_or(|until| now() < until))
        .map(|known| known.found)
}

pub(super) fn remembered<T>(cache: &ProofCache, key: &str, ask: impl FnOnce() -> Settled<T>) -> T
where
    T: serde::Serialize + serde::de::DeserializeOwned,
{
    if let Some(found) = fresh(cache, key) {
        return found;
    }
    kept(cache, key, ask())
}

fn memory_key(spec: &LeanSpec) -> String {
    sha256_hex(&format!("formal_first memory\n{}", spec.namespace))
}

#[derive(Default, serde::Deserialize, serde::Serialize)]
struct Memory {
    goals: Vec<(u64, usize)>,
}

pub(super) fn recall_memory<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
) {
    let memory: Memory = cache.load(&memory_key(spec)).unwrap_or_default();
    checker.recall(memory.goals);
}

pub(super) fn keep_memory<V: Verifier>(
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    spec: &LeanSpec,
) {
    let memory = Memory {
        goals: checker.memory(),
    };
    cache.save(&memory_key(spec), &memory);
}

pub(super) fn kept<T: serde::Serialize>(cache: &ProofCache, key: &str, settled: Settled<T>) -> T {
    let entry = Remembered {
        found: settled.found,
        until: (!settled.by_lean).then(|| now() + UNSETTLED_FOR.as_secs()),
    };
    cache.save(key, &entry);
    entry.found
}

pub(super) fn versioned(spec: &LeanSpec, what: &str, text: &str) -> String {
    let text = format!("{}\n{text}", env!("CARGO_PKG_VERSION"));
    spec.whole_key(what, &text)
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::{
        super::testing::{
            Failing,
            machine,
            table,
        },
        *,
    };

    #[test]
    fn the_memory_of_formal_first_reaches_the_next_run_through_the_cache() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        let taken = vec![(7, 3), (5, 0)];
        let failing = Failing::default();
        let first = Checker::new(&failing, table());
        first.recall(taken.clone());
        keep_memory(&first, &cache, &spec);
        let next = Checker::new(&failing, table());
        recall_memory(&next, &cache, &spec);
        assert_eq!(next.memory(), taken);
    }

    #[test]
    fn a_memory_whose_key_formal_first_could_not_have_written_is_not_recalled() {
        let dir = TempDir::new().expect("a temporary directory");
        let (spec, cache) = machine(&dir);
        cache.save(
            &memory_key(&spec),
            &serde_json::json!({ "goals": [["1\" #exit --", 0], ["7", 3]] }),
        );
        let failing = Failing::default();
        let checker = Checker::new(&failing, table());
        recall_memory(&checker, &cache, &spec);
        assert_eq!(checker.memory(), Vec::<(u64, usize)>::new());
    }
}
