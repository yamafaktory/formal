pub fn placed(xs: Vec<i64>, at: usize) -> Vec<i64> {
    let mut ys = xs.clone();
    ys[at] = 7;
    ys[0] += xs[at];
    ys.push(xs[0]);
    ys
}
