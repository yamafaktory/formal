fn stepped(n: i64) -> i64 {
    n * 3 - 1
}

fn even(n: i64) -> bool {
    n % 2 == 0
}

pub fn mapped(xs: &[i64], k: i64) -> Vec<i64> {
    let base = k;
    let above = |n: i64| n > base;
    let base = 0;
    let more = |n: i64| {
        if above(n) {
            return stepped(n);
        }
        n + base
    };
    let mut held: Vec<i64> = xs.iter().copied().map(more).collect();
    held.extend(xs.iter().copied().filter(|n| above(*n)).map(stepped));
    held.push(more(k));
    held
}

pub fn paired(xs: &[i64], k: i64) -> i64 {
    let mut sum = 0;
    for (at, (x, y)) in xs.iter().zip(xs.iter().skip(1)).enumerate() {
        if at > 2 && even(*x) {
            sum += x * k;
        }
        sum -= y;
    }
    for (_, c) in "a1b22".char_indices() {
        sum += i64::from(c.is_ascii_digit());
    }
    sum
}

pub fn parted(text: &str) -> Vec<String> {
    let (first, rest) = text.split_once(':').unwrap_or((text, ""));
    let held = rest
        .split_once(',')
        .map_or_else(Vec::new, |(a, b)| vec![a, b]);
    let mut found: Vec<String> = held.into_iter().map(str::trim).map(String::from).collect();
    let more = text.find('!').map(|at| text[at..].to_string());
    found.extend(more.into_iter().chain(Some(first.to_string())));
    found
}
