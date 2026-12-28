use std::ops::{
    Add,
    BitAnd,
    BitOr,
    Shl,
    Shr,
};

pub fn read_wide(items: &[u8]) -> (u64, i16) {
    let small: [u8; 2] = items[1..3].try_into().expect("two items");
    (
        u64::from_be_bytes(items[..8].try_into().unwrap()),
        i16::from_le_bytes(small),
    )
}

pub fn written_bytes(n: i32, m: u16) -> (Vec<u8>, [u8; 2]) {
    let mut out = vec![0; 6];
    out[..4].copy_from_slice(&n.to_be_bytes());
    out[4..].copy_from_slice(&m.to_le_bytes()[..2]);
    (out, m.to_be_bytes())
}

pub fn by_method(n: u32, by: u8) -> u8 {
    n.shr(16_u8).bitand(255).shl(by).bitor(1).add(n / 2) as u8
}

pub fn read_later(text: &str, n: i64) -> (Option<u16>, u8) {
    let read = text.parse().ok();
    let small: u8 = n.try_into().unwrap_or(3);
    (read, small)
}

pub fn own_copy(n: u8) -> (u8, u8) {
    let mut n = n;
    let held = move |k: u8| k / 2 + n;
    n = 5;
    (held(4), run_with(9, held) + n)
}

fn run_with(k: u8, step: impl Fn(u8) -> u8) -> u8 {
    step(k)
}

pub fn told(items: &[u8]) -> (Vec<u8>, usize) {
    let mut out = Vec::new();
    let mut n = 0;
    let mut tell = |k: u8, twice: bool| {
        n += 1;
        if twice {
            out.push(k);
        }
        out.push(100 / k);
        out.len()
    };
    let first = tell(3, true);
    for item in items {
        tell(*item, *item > 1);
    }
    let last = tell(4, first > 1);
    out.push(1);
    (out, n + last)
}

pub fn drawn_from(items: &[u8]) -> u8 {
    let mut held = items.iter();
    let mut next = || held.next().copied();
    let first = next().unwrap_or(1);
    first / 2 + next().unwrap_or(2)
}
