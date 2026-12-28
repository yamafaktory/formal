use std::ops::Range;

#[derive(Debug, Clone, PartialEq)]
pub struct Span {
    pub at: Range<usize>,
    pub line: u32,
}

const STARTS: &[u16] = &[0, 2, 3, 3, 6];
const HELD: &[(u8, u8)] = &[
    (1, 4),
    (5, 5),
    (9, 20),
    (30, 31),
    (33, 60),
    (70, 71),
    (90, 99),
];

pub fn part_for(n: u8) -> (usize, bool) {
    let at = (n / 16) as usize;
    let range = STARTS
        .get(at..(at + 2))
        .map_or(5..7, |r| (r[0] as usize)..((r[1] + 1) as usize));
    let held = &HELD[range];
    (
        held.len(),
        held.iter().any(|(low, high)| *low <= n && n <= *high),
    )
}

pub fn cut_out(items: &[i64], from: usize, to: usize) -> (usize, Option<i64>) {
    let kept = from..to;
    if kept.is_empty() {
        return (kept.len(), items[kept].first().copied());
    }
    let whole = items.get(kept.clone()).map_or(0, |part| part.len());
    (whole, items[kept.start..].iter().max().copied())
}

pub fn walked(low: u8, high: u8, n: u8) -> (u64, bool) {
    let range = if low < high { low..high } else { high..low };
    let mut total = 0;
    for at in range.clone() {
        total += at as u64;
    }
    let even = range.clone().filter(|at| at % 2 == 0).count() as u64;
    (total + even, range.contains(&n))
}

pub fn widened(span: &Span, by: usize) -> Span {
    let start = span.at.start.saturating_sub(by);
    Span {
        at: start..span.at.end + by,
        line: span.line,
    }
}

pub fn split_range(range: Range<u32>) -> (Range<u32>, Range<u32>) {
    let middle = range.start / 2 + range.end / 2;
    (range.start..middle, middle..range.end)
}
