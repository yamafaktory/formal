pub fn shifted(n: i64) -> i64 {
    n + 100
}

pub fn climbed(n: i64) -> i64 {
    const STEP: i64 = 3;

    struct Pair {
        low: i64,
        high: i64,
    }

    fn shifted(n: i64) -> Pair {
        Pair {
            low: n - STEP,
            high: n + STEP,
        }
    }

    let held = shifted(n);
    held.high * 2 - held.low
}

pub fn level(n: i64) -> i64 {
    shifted(n) - 1
}
