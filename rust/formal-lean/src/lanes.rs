//! Lean runs that do not depend on each other, spread over threads.

use std::{
    sync::atomic::{
        AtomicUsize,
        Ordering,
    },
    thread,
};

use crate::env::Env;

const DEFAULT_LANES: usize = 4;

/// How many Lean runs go at once: the number `FORMAL_LANES` gives, or else half the hardware
/// threads up to [`DEFAULT_LANES`], and at least one.
#[must_use]
pub fn lanes(env: &Env) -> usize {
    env.number::<usize>("FORMAL_LANES")
        .unwrap_or_else(|| {
            thread::available_parallelism()
                .map_or(1, |threads| (threads.get() / 2).min(DEFAULT_LANES))
        })
        .max(1)
}

/// `each` of `items` on up to `lanes` threads, with the results in the order of `items`.
pub fn in_parallel<T: Sync, R: Send>(
    items: &[T],
    lanes: usize,
    each: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let mut done: Vec<(usize, R)> = thread::scope(|scope| {
        let workers: Vec<_> = (0..lanes.clamp(1, items.len().max(1)))
            .map(|_| {
                scope.spawn(|| {
                    let mut taken = Vec::new();
                    loop {
                        let at = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(at) else {
                            return taken;
                        };
                        taken.push((at, each(item)));
                    }
                })
            })
            .collect();
        workers
            .into_iter()
            .flat_map(|worker| {
                worker
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    });
    done.sort_by_key(|(at, _)| *at);
    done.into_iter().map(|(_, result)| result).collect()
}

#[cfg(test)]
mod tests {
    use std::{
        sync::Barrier,
        time::Duration,
    };

    use super::*;

    #[test]
    fn the_results_keep_the_order_of_the_items() {
        let items: Vec<u64> = (0..20).collect();
        let doubled = in_parallel(&items, 4, |n| {
            thread::sleep(Duration::from_millis(20 - n));
            n * 2
        });
        assert_eq!(doubled, (0..20).map(|n| n * 2).collect::<Vec<_>>());
    }

    #[test]
    fn up_to_lanes_items_run_at_once() {
        let meet = Barrier::new(3);
        let running = AtomicUsize::new(0);
        let most = AtomicUsize::new(0);
        in_parallel(&[0u8; 6], 3, |_| {
            most.fetch_max(running.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
            meet.wait();
            running.fetch_sub(1, Ordering::SeqCst);
        });
        assert_eq!(most.load(Ordering::SeqCst), 3);
        let running = AtomicUsize::new(0);
        let most = AtomicUsize::new(0);
        in_parallel(&[0u8; 6], 1, |_| {
            most.fetch_max(running.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
            thread::sleep(Duration::from_millis(5));
            running.fetch_sub(1, Ordering::SeqCst);
        });
        assert_eq!(most.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn formal_lanes_sets_the_lanes_and_half_the_threads_up_to_four_is_the_default() {
        assert_eq!(lanes(&Env::from_pairs([("FORMAL_LANES", "3")])), 3);
        assert_eq!(lanes(&Env::from_pairs([("FORMAL_LANES", "0")])), 1);
        assert_eq!(lanes(&Env::from_pairs([("FORMAL_LANES", "12")])), 12);
        let default = thread::available_parallelism()
            .map_or(1, |threads| (threads.get() / 2).clamp(1, DEFAULT_LANES));
        assert_eq!(lanes(&Env::from_pairs([("FORMAL_LANES", "many")])), default);
        assert_eq!(lanes(&Env::from_pairs::<&str, &str>([])), default);
    }

    #[test]
    fn no_items_give_no_results() {
        assert_eq!(in_parallel(&[] as &[u8], 4, |n| *n), Vec::<u8>::new());
    }
}
