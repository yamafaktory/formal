//! Work on a large text that several threads share. The items of a file do not depend on each other,
//! so each thread takes some of them, and the results come in the order of the text.

use std::ops::Range;

use tree_sitter::Node;

use super::STACK;

/// A text below this many bytes is work for one thread.
const LARGE: usize = 400_000;
const THREADS: usize = 8;

/// The ranges of the items below `root`, one for each thread. A small text has one range.
fn shares(root: Node<'_>) -> Vec<Range<usize>> {
    let whole = root.byte_range();
    let threads = std::thread::available_parallelism().map_or(1, |count| count.get().min(THREADS));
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

/// What `work` gives for each range of items below `root`.
pub(super) fn shared<T: Send>(root: Node<'_>, work: impl Fn(Range<usize>) -> T + Sync) -> Vec<T> {
    let shares = shares(root);
    if let [only] = shares.as_slice() {
        return vec![work(only.clone())];
    }
    let work = &work;
    std::thread::scope(|scope| {
        let start = |share: Range<usize>| {
            let thread = std::thread::Builder::new().stack_size(STACK);
            thread.spawn_scoped(scope, move || work(share))
        };
        let running: Vec<_> = shares
            .iter()
            .map(|share| (share, start(share.clone())))
            .collect();
        let done = |(share, thread): (&Range<usize>, std::io::Result<_>)| match thread {
            Ok(thread) => {
                let thread: std::thread::ScopedJoinHandle<'_, T> = thread;
                let found = thread.join();
                found.unwrap_or_else(|why| std::panic::resume_unwind(why))
            }
            Err(_) => work(share.clone()),
        };
        running.into_iter().map(done).collect()
    })
}

#[cfg(test)]
mod tests {
    use tree_sitter::Parser;

    use super::*;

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
