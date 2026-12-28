pub fn host(url: &str) -> Option<&str> {
    let rest = url.strip_prefix("http://")?;
    match rest.find('/') {
        Some(at) => Some(&rest[..at]),
        None if rest.is_empty() => None,
        None => Some(rest.trim()),
    }
}

pub fn masked(text: &str, keep: usize) -> String {
    let mut out = String::new();
    for (i, c) in text.chars().enumerate() {
        if i < keep || c == '-' {
            out.push(c);
        } else if c.is_ascii_digit() {
            out.push_str("#é");
        } else {
            out.push(c.to_ascii_uppercase());
        }
    }
    out
}

pub fn score(c: char, name: &str) -> u32 {
    let base = match c {
        'a'..='f' => 10 + (c as u32 - 'a' as u32),
        '\'' | '\u{e9}' => 1,
        _ => 0,
    };
    let bytes = name.as_bytes();
    if bytes.len() > 2 && bytes[1] == b'x' && name.contains("x\"") {
        return base + bytes[2] as u32;
    }
    if name < "m" {
        base
    } else {
        base + name.len() as u32
    }
}

pub fn middle(text: &str, from: usize, to: usize) -> String {
    text[from..to].to_string() + &text[to..]
}

pub fn words(xs: &[i32], n: usize) -> Vec<i32> {
    let mut out = Vec::new();
    for x in &xs[n..] {
        if !out.contains(x) {
            out.push(*x);
        }
    }
    out
}
