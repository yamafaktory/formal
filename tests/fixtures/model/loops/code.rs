pub fn gcd(a: u32, b: u32) -> u32 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        let rest = a % b;
        a = b;
        b = rest;
    }
    a
}

pub fn digits(n: u32, base: u32) -> Vec<u32> {
    let mut n = n;
    let mut found = Vec::new();
    loop {
        if base < 2 {
            return found;
        }
        found.push(n % base);
        n /= base;
        if n == 0 {
            break;
        }
    }
    found.reverse();
    found
}

pub fn balanced(text: &str) -> (bool, usize) {
    let mut open = Vec::new();
    let mut letters = text.chars();
    let mut seen = 0;
    while let Some(c) = letters.next() {
        seen += 1;
        match c {
            '(' | '[' => open.push(c),
            ')' | ']' => {
                let wanted = if c == ')' { '(' } else { '[' };
                if open.pop() != Some(wanted) {
                    return (false, seen);
                }
            }
            _ => continue,
        }
    }
    (open.is_empty(), seen)
}

pub fn edited(xs: &[i64], k: i64) -> Vec<i64> {
    let mut held = xs.to_vec();
    held.insert(1, k);
    let first = held.remove(0);
    held.sort();
    held.dedup();
    held.extend(xs.iter().filter(|x| **x > first));
    if held.len() > 3 {
        held.swap(0, 2);
        held.truncate(5);
    }
    while held.len() > 1 && held[0] == k {
        held.remove(0);
    }
    held
}

pub fn runs(text: &str) -> Vec<String> {
    let mut letters = text.chars().peekable();
    let mut found = Vec::new();
    let mut held = String::new();
    while let Some(c) = letters.next() {
        held.push(c);
        if letters.peek() != Some(&c) {
            found.push(held.clone());
            held.clear();
        }
    }
    found
}
