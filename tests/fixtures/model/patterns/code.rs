pub fn grade(x: Option<i64>, y: i32) -> i64 {
    match x {
        Some(v) if v > 100 => v / 2,
        Some(0) | None => -1,
        Some(-1) => 3,
        Some(n @ 1..=3) => n + 10,
        Some(5..9) => 4,
        Some(v) => match y {
            i32::MAX => 0,
            1 => v,
            _ => {
                let v = 7;
                v
            }
        },
    }
}
pub fn pair(p: (i64, bool), q: Option<i64>) -> (i64, bool) {
    let (a, mut b) = p;
    let mut c = p.0;
    (b, c) = (!b, a.wrapping_add(1));
    let Some(z) = q else {
        return (c, b);
    };
    if let Some(w) = q
        && w > 3
        && z != 5
    {
        return (w, b);
    }
    if let (3, true) = p {
        c = 99;
    }
    {
        let c = 5;
        let _ = c;
    }
    (c, a < z)
}
pub fn attempt(x: Option<i64>, y: i64) -> Option<i64> {
    let v = x?;
    let w = v.checked_add(y)?;
    if w == 3 { None } else { Some(w) }
}
