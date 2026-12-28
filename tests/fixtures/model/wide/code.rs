use std::{
    cmp::Ordering,
    option,
    result,
};

const BASE: usize = 3;
static LIMIT: u8 = 9;

mod deep {
    pub const MORE: usize = 4;
    pub fn sum() -> usize {
        super::BASE + MORE
    }
}

pub fn reached(n: usize) -> result::Result<usize, u8> {
    let held: option::Option<usize> = Some(n);
    match held {
        Some(ref n) if *n < deep::sum() + deep::MORE => Ok(*n + const { 3 + 4 }),
        _ => Err(LIMIT),
    }
}

pub fn totals(xs: &[u8]) -> (u8, u32) {
    let small: u32 = xs.iter().map(|x| u32::from(*x)).sum();
    let odd = xs.iter().filter(|x| **x % 2 == 1);
    (
        xs.iter().sum(),
        odd.map(|x: &u8| u32::from(*x) + small).product::<u32>(),
    )
}

pub fn split(xs: &[i64]) -> (i64, Vec<i64>) {
    match xs {
        [] => (0, vec![]),
        [only] => (*only, vec![1]),
        [1, rest @ ..] => (1, rest.to_vec()),
        [first, middle @ .., 0] => (*first, middle.to_vec()),
        [.., a, _] => (*a, vec![2]),
    }
}

pub fn outer(xs: [u8; 4]) -> u8 {
    let [a, .., b] = xs;
    a ^ b
}

pub fn jumps(xs: &[i64], n: i64) -> (i64, i64) {
    let mut seen = 0;
    let mut last = 0;
    'rows: for x in xs {
        for step in 0..4 {
            if *x == step {
                continue 'rows;
            }
            if *x + step == n {
                break 'rows;
            }
            seen += 1;
        }
        last = *x;
    }
    (seen, last)
}

pub fn deeper(n: u8) -> u32 {
    let mut count = 0;
    'out: for round in 0..6 {
        'mid: for step in 0..5 {
            for more in 0..4 {
                count += 1;
                if more + step == round {
                    continue 'out;
                }
                if count % 5 == 0 {
                    break 'mid;
                }
                if count > u32::from(n) {
                    break 'out;
                }
                if more == 2 {
                    continue 'mid;
                }
            }
            count += 3;
        }
        count += 2;
    }
    count
}

pub fn compared(a: i32, b: i32, left: &str, right: &str) -> (Ordering, bool, u8) {
    let order = a.cmp(&b).then(left.cmp(right));
    let size = match order.reverse() {
        Ordering::Less => 1,
        Ordering::Equal => 2,
        Ordering::Greater => 3,
    };
    (order, a.cmp(&b).is_le(), size)
}
