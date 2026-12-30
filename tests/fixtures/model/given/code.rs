use std::fmt;

pub fn count_by(items: &[u8], test: impl Fn(u8) -> bool) -> usize {
    let mut n = 0;
    for item in items {
        if test(*item) {
            n += 1;
        }
    }
    n
}

fn is_low(item: u8) -> bool {
    100 / item > 20
}

pub fn above_or_low(items: &[u8], item: u8) -> (usize, usize) {
    (
        count_by(items, |held| held > item),
        count_by(items, |held| held % 2 == 0) + count_by(items, is_low),
    )
}

fn each_line<P>(parts: &[P], line: impl Fn(usize, &P) -> String) -> Vec<String> {
    parts
        .iter()
        .enumerate()
        .map(|(at, part)| line(at, part))
        .collect()
}

pub fn numbered_lines(items: &[u8], names: &[String], at: u8) -> (Vec<String>, Vec<String>) {
    (
        each_line(items, |n, item| format!("{n}: {}", item / at)),
        each_line(names, |n, name| {
            if n > 0 {
                name.clone()
            } else {
                format!("{at}{name}")
            }
        }),
    )
}

fn run_twice<F: Fn(u8) -> u8>(n: u8, change: F) -> u8 {
    let held = count_by(&[n, 3], |item| change(item) > 3);
    change(change(n)) + held as u8
}

pub fn changed_twice(n: u8, k: u8) -> u8 {
    let half = |item: u8| item / 2 + k;
    run_twice(n, |item| half(item)) - run_twice(n, half)
}

fn join_words<F, G>(text: &str, mut word: F, mut mark: G, f: &mut fmt::Formatter) -> fmt::Result
where
    F: FnMut(&str, &mut fmt::Formatter) -> fmt::Result,
    G: FnMut(&mut fmt::Formatter) -> fmt::Result,
{
    let mut first = true;
    for held in text.split(' ') {
        if !first {
            mark(f)?;
        }
        first = false;
        word(held, f)?;
    }
    Ok(())
}

fn loud(text: &str, f: &mut fmt::Formatter) -> fmt::Result {
    for letter in text.chars() {
        write!(f, "{}", letter.to_uppercase())?;
    }
    Ok(())
}

pub struct Loud<T: AsRef<str>>(pub T);

impl<T: AsRef<str>> fmt::Display for Loud<T> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        join_words(self.0.as_ref(), loud, |f| write!(f, "_"), f)
    }
}

pub fn loudly(text: &str) -> String {
    Loud(text).to_string()
}

pub struct Picky(pub u8);

impl fmt::Display for Picky {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "<{}", self.0)?;
        if self.0 == 1 {
            return Err(fmt::Error);
        }
        f.write_str(">")
    }
}

pub struct Pair {
    pub left: Picky,
    pub right: u8,
}

impl fmt::Display for Pair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if write!(f, "{}{}|", self.left, Picky(self.right)).is_err() {
            write!(f, "?")?;
        }
        Ok(())
    }
}

pub fn picky_text(n: u8) -> String {
    format!("[{}]", Picky(n))
}

pub fn pair_text(left: u8, right: u8) -> String {
    let pair = Pair {
        left: Picky(left),
        right,
    };
    format!("{pair} {}", pair.to_string().len())
}
