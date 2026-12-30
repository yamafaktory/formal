use std::collections::{
    BTreeMap,
    BTreeSet,
    HashMap,
    HashSet,
};

pub fn repeated(xs: &[i64]) -> (bool, Vec<i64>) {
    let mut seen = HashSet::new();
    let mut twice = Vec::new();
    for x in xs {
        if !seen.insert(*x) {
            twice.push(*x);
        }
    }
    (seen.len() == xs.len(), twice)
}

pub fn merged(left: &BTreeSet<i64>, xs: &[i64]) -> Vec<i64> {
    let right: BTreeSet<i64> = xs.iter().copied().collect();
    let mut both = left.clone();
    both.extend(right.iter().copied());
    let gone = both.remove(&3);
    let apart: Vec<i64> = left.difference(&right).copied().collect();
    for x in &apart {
        both.remove(x);
    }
    if gone && left.is_subset(&right) {
        return apart;
    }
    both.iter().map(|x| x % 10).collect()
}

pub fn renamed(names: &BTreeMap<String, i64>, name: &str, n: i64) -> BTreeMap<String, i64> {
    let mut held = names.clone();
    match held.insert(name.to_string(), n) {
        Some(before) if before == n => held.clear(),
        Some(before) => {
            held.insert("before".to_string(), before);
        }
        None if names.contains_key("a") => {
            held.remove("a");
        }
        None => {}
    }
    held
}

pub fn priced(names: &[&str]) -> i64 {
    let prices = HashMap::from([("a", 3), ("b", 5), ("a", 4)]);
    let mut sum = 0;
    for name in names {
        sum += prices.get(name).copied().unwrap_or(1);
    }
    sum * prices["a"]
}

pub fn letters_held(text: &str) -> String {
    let held = text.chars().collect::<BTreeSet<_>>();
    let mut found = BTreeMap::new();
    for (at, c) in text.char_indices() {
        found.insert(c, at);
    }
    let mut out = String::new();
    for (c, at) in &found {
        if held.contains(c) && at % 2 == 0 {
            out.push(*c);
        }
    }
    out
}

pub fn spanned(xs: &[i64], low: i64, high: i64) -> (Vec<i64>, (Option<i64>, usize)) {
    let mut held = BTreeMap::from([(0, 0)]);
    for (at, x) in xs.iter().enumerate() {
        held.insert(*x, at as i64);
    }
    let keys: BTreeSet<i64> = held.keys().copied().collect();
    let last = held.range(..high).next_back().map(|(&key, _)| key);
    let mut places = Vec::new();
    for place in held.range(low..=high).map(|(_, &at)| 6 / (at - 3)) {
        if place == -6 {
            break;
        }
        places.push(place);
    }
    (places, (last, keys.range(low..).count()))
}
