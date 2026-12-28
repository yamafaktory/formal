pub fn midpoint(low: i32, high: i32) -> i32 {
    (low + high) / 2
}
const LIMIT: i64 = 40;
pub fn sign(x: i64) -> i64 {
    if x < 0 {
        -1
    } else if x == 0 {
        0
    } else {
        1
    }
}
pub fn capped(xs: &[i64], cap: i64) -> Option<i64> {
    let mut out = 0;
    for i in 0..xs.len() {
        if xs[i] < 0 || out / xs[i] > LIMIT {
            continue;
        }
        out += xs[i] * sign(cap);
        if out > cap {
            return None;
        }
    }
    let r = if out != 7 { out } else { xs[0].wrapping_mul(3) };
    Some(r)
}
pub fn same<T: Copy>(x: T) -> T {
    x
}
pub fn text(s: &str) -> usize {
    s.len()
}
