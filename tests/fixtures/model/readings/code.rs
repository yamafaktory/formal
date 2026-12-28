use std::num::ParseIntError;

pub trait Source {
    type Item;
    fn double(&self, n: Self::Item) -> Self::Item;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Gauge {
    pub step: u8,
}

impl Source for Gauge {
    type Item = u8;

    fn double(&self, n: Self::Item) -> Self::Item {
        n * 2 + self.step
    }
}

pub fn port(text: &str) -> Result<u16, ParseIntError> {
    let held = text.trim_matches(|c: char| c == '<' || c == '>');
    let found = held.parse::<u16>()?;
    Ok(found)
}

pub fn signed(text: &str) -> Option<i8> {
    text.split(',').find_map(|part| part.parse::<i8>().ok())
}

pub fn squares(low: u8, high: u8) -> Vec<u32> {
    (low..high)
        .map(|n| u32::from(n) * u32::from(n))
        .filter(|n| !(10..=50).contains(n))
        .collect()
}

pub fn named(n: i32) -> String {
    let small = (0..10).contains(&n).then_some(n);
    let word = (n < 0).then(|| (n + 1).to_string());
    word.unwrap_or_default() + &small.unwrap_or_default().to_string()
}

pub fn picked(left: Option<u8>, right: Option<u8>) -> u8 {
    match (left, right) {
        (Some(n), None) | (None, Some(n)) if n > 9 => n,
        (Some(a), Some(b)) => a.max(b),
        (Some(_), _) | (_, Some(_)) => 1,
        _ => 0,
    }
}

pub fn wrapped(n: i64) -> Box<i64> {
    let held = Box::new(n);
    Box::new(*held + 1)
}
