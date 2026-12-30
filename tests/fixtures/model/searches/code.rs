use std::cmp::Ordering::{
    Equal,
    Greater,
    Less,
};

use self::Kind::*;

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Kind {
    Low,
    High,
    Other(u32),
}

const TABLE: &[(u32, u32, Kind)] = &[
    (2, 5, Low),
    (8, 8, High),
    (10, 20, Other(3)),
    (30, 31, Low),
    (40, 99, High),
];

pub fn kind_of(n: u32) -> (u32, u32, Kind) {
    match TABLE.binary_search_by(|&(lo, hi, _)| {
        if lo <= n && n <= hi {
            Equal
        } else if hi < n {
            Less
        } else {
            Greater
        }
    }) {
        Ok(at) => TABLE[at],
        Err(at) => (
            if at > 0 { TABLE[at - 1].1 + 1 } else { 0 },
            TABLE.get(at).map(|c| c.0 - 1).unwrap_or(u32::MAX),
            Other(7),
        ),
    }
}

pub fn matched_pair(n: u32, m: u32) -> u32 {
    let of = |n: u32| kind_of(n).2;
    match (of(n), of(m)) {
        (Low, High) => 1,
        (Low, _) => 2,
        (Other(held), Low | High) => held,
        (High, Other(held)) if held > 3 => held + 1,
        (_, _) => 0,
    }
}

pub fn searched_for(items: &[i64], n: i64) -> (bool, usize) {
    match items.binary_search_by(|held| held.cmp(&n)) {
        Ok(at) => (true, at),
        Err(at) => (false, at),
    }
}

pub fn divided_up(items: &[u8], size: u8) -> (usize, usize, usize) {
    let size = size as usize;
    let mut last = 0;
    for part in items.chunks(size) {
        last = part.len();
    }
    let whole = items.chunks_exact(size).count();
    let rising = items
        .windows(size)
        .filter(|part| part[0] < part[size - 1])
        .count();
    (last, whole, rising)
}

pub fn zeros(n: u32, m: u8, w: u16) -> (u32, u32, u32, u32) {
    (
        n.leading_zeros(),
        n.trailing_zeros(),
        m.leading_zeros(),
        w.trailing_zeros(),
    )
}

pub fn both_ends(text: &str) -> (Option<char>, Option<char>, usize) {
    let mut letters = text.chars();
    let last = letters.next_back();
    let first = letters.next();
    (first, last, letters.count())
}
