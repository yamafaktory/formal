//! Work on a large text that several threads share. The items of a file do not depend on each other,
//! so each thread takes some of them, and the results come in the order of the text.

use std::{
    ops::Range,
    sync::atomic::{
        AtomicUsize,
        Ordering,
    },
};

use tree_sitter::Node;

use super::STACK;

/// A text below this many bytes is work for one thread.
const LARGE: usize = 400_000;
const THREADS: usize = 8;

fn threads() -> usize {
    std::thread::available_parallelism().map_or(1, |count| count.get().min(THREADS))
}

/// The ranges of the items below `root`, one for each thread. A small text has one range.
fn shares(root: Node<'_>) -> Vec<Range<usize>> {
    let whole = root.byte_range();
    let threads = threads();
    if whole.len() < LARGE || threads == 1 {
        return vec![whole];
    }
    let size = whole.len() / threads;
    let mut found: Vec<Range<usize>> = Vec::new();
    let mut cursor = root.walk();
    for child in root
        .children(&mut cursor)
        .filter(|child| !child.byte_range().is_empty())
    {
        match found.last_mut().filter(|last| last.len() < size) {
            Some(last) => last.end = child.end_byte(),
            None => found.push(child.byte_range()),
        }
    }
    found
}

/// What `work` gives for each number below `count`, in their order. Several threads share the work.
pub(super) fn each<T: Send>(count: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let (work, next) = (&work, &AtomicUsize::new(0));
    let own = move || {
        let numbers = std::iter::repeat_with(|| next.fetch_add(1, Ordering::Relaxed));
        let numbers = numbers.take_while(|at| *at < count);
        numbers.map(|at| (at, work(at))).collect::<Vec<_>>()
    };
    let threads = threads().min(count);
    if threads < 2 {
        return (0..count).map(work).collect();
    }
    let mut found = std::thread::scope(|scope| {
        let start = |_| {
            let thread = std::thread::Builder::new().stack_size(STACK);
            thread.spawn_scoped(scope, own).ok()
        };
        let running: Vec<_> = (0..threads).filter_map(start).collect();
        let mut found = if running.is_empty() {
            own()
        } else {
            Vec::new()
        };
        for thread in running {
            let held = thread.join();
            found.extend(held.unwrap_or_else(|why| std::panic::resume_unwind(why)));
        }
        found
    });
    found.sort_by_key(|(at, _)| *at);
    found.into_iter().map(|(_, found)| found).collect()
}

/// What `work` gives for each range of items below `root`.
pub(super) fn shared<T: Send>(root: Node<'_>, work: impl Fn(Range<usize>) -> T + Sync) -> Vec<T> {
    let shares = shares(root);
    each(shares.len(), |at| work(shares[at].clone()))
}

#[cfg(test)]
mod tests {
    use tree_sitter::Parser;

    use super::*;

    #[test]
    fn each_result_comes_in_the_order_of_the_work() {
        assert_eq!(
            each(100, |at| at * 2),
            (0..100).map(|at| at * 2).collect::<Vec<_>>()
        );
    }

    #[test]
    fn each_item_of_a_large_text_has_one_share_and_keeps_its_place() {
        let text = "fn f() {}\nconst A: u8 = 1;\n".repeat(LARGE / 20);
        let mut parser = Parser::new();
        let rust = tree_sitter_rust::LANGUAGE.into();
        parser.set_language(&rust).expect("the grammar loads");
        let tree = parser.parse(&text, None).expect("a tree");
        let found = shared(tree.root_node(), |share| text[share].to_string());
        assert!(
            found.len() > 1 || std::thread::available_parallelism().is_ok_and(|n| n.get() == 1)
        );
        assert_eq!(found.join("\n"), text.trim_end());
    }
}
