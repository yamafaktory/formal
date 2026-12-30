#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Stamp {
    pub major: u8,
    pub minor: u8,
}

impl Stamp {
    pub const LEAST: Self = Self { major: 1, minor: 4 };

    pub fn fits(&self, other: Self) -> (bool, bool, bool) {
        (
            *self >= Self::LEAST,
            *self < other,
            (self.minor, 3) <= (other.major, 2),
        )
    }
}

pub fn halvings(n: u64) -> u32 {
    if n < 2 {
        return 0;
    }
    let mut more = halvings(n / 2);
    if n % 2 == 1 {
        more += 1;
    }
    more
}

pub fn nested(text: &str) -> Option<usize> {
    let Some(rest) = text.strip_prefix('(') else {
        return text.is_empty().then_some(0);
    };
    let inner = nested(rest.strip_suffix(')')?)?;
    Some(inner + 1)
}

pub fn columns(n: i32, name: &str) -> String {
    let low = (n & 255) as u8;
    format!(
        "[{n:05}|{:>4}|{:-<6}|{name:^5}|{low:02x}|{:03}]",
        n, name, low
    )
}

pub fn ranged(xs: &[i64], from: usize, to: usize) -> Option<i64> {
    let held = xs.get(from..to)?;
    let last = xs.get(1..)?;
    let first = xs.get(..to)?;
    Some(held.len() as i64 * 100 + last.len() as i64 * 10 + first.len() as i64)
}

pub fn quoted(c: u8) -> bool {
    match c {
        // Not in single quotes.
        b'\'' => false,
        // Fish reads it as an escape.
        b'\\' => false,
        _ => c.is_ascii(),
    }
}

pub fn raised(a: i32, b: u32) -> i32 {
    a.pow(b) - 1
}

pub fn spread(a: u16, b: u16) -> (u16, u32) {
    (a.abs_diff(b), (a ^ b).count_ones())
}
