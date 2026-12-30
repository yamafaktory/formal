//! The changes of one round, applied to the text and told to the tree of the round before.

use std::ops::Range;

use tree_sitter::{
    InputEdit,
    Node,
    Point,
};

use super::macros::newlines;

pub(super) struct Call {
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) whole: usize,
    pub(super) text: String,
}

impl Call {
    pub(super) fn of(start: usize, end: usize, text: String) -> Self {
        let whole = end;
        Self {
            start,
            end,
            whole,
            text,
        }
    }
}

pub(super) struct Near(Vec<(usize, usize)>);

impl Near {
    fn of(changed: Vec<(usize, usize)>) -> Self {
        Self(merged(changed))
    }

    /// The items of `share`, without those that only touch it.
    pub(super) fn only(share: &Range<usize>) -> Self {
        Self(vec![(share.start + 1, share.end - 1)])
    }

    pub(super) fn holds(&self, node: Node<'_>) -> bool {
        let (start, end) = (node.start_byte(), node.end_byte());
        let at = self.0.partition_point(|(_, last)| *last < start);
        self.0.get(at).is_some_and(|(first, _)| *first <= end)
    }
}

pub(super) struct Rewritten {
    pub(super) text: String,
    pub(super) near: Near,
    pub(super) edits: Vec<InputEdit>,
}

fn merged(mut ranges: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    ranges.sort_unstable();
    let mut held: Vec<(usize, usize)> = Vec::new();
    for (start, end) in ranges {
        match held.last_mut() {
            Some((_, last)) if start <= *last => *last = end.max(*last),
            _ => held.push((start, end)),
        }
    }
    held
}

fn after(from: Point, text: &str) -> Point {
    match text.rfind('\n') {
        Some(at) => Point::new(from.row + newlines(text), text.len() - at - 1),
        None => Point::new(from.row, from.column + text.len()),
    }
}

fn blank(text: &str) -> String {
    let blank = |byte: u8| if byte == b'\n' { '\n' } else { ' ' };
    text.bytes().map(blank).collect()
}

pub(super) fn applied(source: &str, blanks: Vec<(usize, usize)>, calls: Vec<Call>) -> Rewritten {
    let mut changes: Vec<Call> = Vec::new();
    let mut calls = calls.into_iter().peekable();
    let mut from = 0;
    for (start, end) in merged(blanks) {
        while let Some(call) = calls.next_if(|call| call.start <= start) {
            from = call.end;
            changes.push(call);
        }
        let mut start = start.max(from);
        while let Some(call) = calls.next_if(|call| call.start < end) {
            let text = blank(&source[start..call.start]);
            changes.push(Call::of(start, call.start, text));
            start = call.end;
            changes.push(call);
        }
        if start < end {
            changes.push(Call::of(start, end, blank(&source[start..end])));
        }
        from = start.max(end);
    }
    changes.extend(calls);
    let mut text = String::with_capacity(source.len());
    let (mut at, mut place) = (0, Point::new(0, 0));
    let (mut near, mut edits) = (Vec::new(), Vec::new());
    for change in changes {
        let kept = &source[at..change.start];
        let old = &source[change.start..change.end];
        text += kept;
        let start = text.len();
        text += &change.text;
        let start_position = after(place, kept);
        place = after(start_position, &change.text);
        near.push((start, text.len() + change.whole - change.end));
        edits.push(InputEdit {
            start_byte: start,
            old_end_byte: start + old.len(),
            new_end_byte: text.len(),
            start_position,
            old_end_position: after(start_position, old),
            new_end_position: place,
        });
        at = change.end;
    }
    text += &source[at..];
    Rewritten {
        text,
        near: Near::of(near),
        edits,
    }
}
