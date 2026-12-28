fn halved(n: i64, by: i64) -> i64 {
    n / by
}

pub fn kept(xs: &[i64], k: i64) -> Vec<i64> {
    xs.iter()
        .filter(|x| **x != k)
        .map(|x| halved(*x, k))
        .collect()
}

pub fn searched(xs: &[i64], k: i64) -> (Option<i64>, bool) {
    let first = xs.iter().copied().find(|x| 12 / (x - k) > 1);
    let every = xs.iter().all(|&x| x != k && 12 / (x - k) < 9);
    (first, every)
}

pub fn located(xs: &[i64], k: i64) -> (Option<usize>, Option<i64>) {
    let at = xs.iter().position(|x| 12 / (x - k) == 12);
    let held = xs.iter().find_map(|x| {
        if *x > k {
            return Some(x - k);
        }
        None
    });
    (at, held)
}

pub fn signs(xs: &[i64], k: i64) -> Vec<bool> {
    xs.iter()
        .map(|x| {
            let rest = x % 7;
            if rest == k {
                return true;
            }
            rest > 3
        })
        .collect()
}

pub fn trail(xs: &[i64], k: i64) -> Vec<i64> {
    xs.iter()
        .enumerate()
        .skip(1)
        .filter_map(|(at, x)| if at == 2 { None } else { Some(*x) })
        .chain(xs.iter().rev().take(2).copied())
        .zip(xs.iter())
        .flat_map(|(a, b)| {
            if a == *b {
                [a, a].to_vec()
            } else {
                [a, k].to_vec()
            }
        })
        .collect::<Vec<_>>()
}

pub fn total(xs: &[i64], k: i64) -> i64 {
    xs.iter().fold(k, |sum, x| sum + x)
}

pub fn chosen(x: Option<i64>, k: i64) -> (i64, bool) {
    let next = x.as_ref().and_then(|n| n.checked_add(k)).filter(|n| *n > 3);
    let far = next.is_some_and(|n| 12 / n > 1) || x.is_none_or(|n| n > k);
    let held = next
        .map(|n| n / k)
        .or_else(|| x.map(|n| n % 5))
        .unwrap_or_else(|| k + 1);
    (held + x.map_or(k, |n| n / 2) / 2, far)
}
