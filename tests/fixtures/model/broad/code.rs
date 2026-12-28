#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Rank {
    pub level: u8,
    pub order: i16,
}

fn larger<T: PartialOrd + Copy>(a: T, b: T) -> T {
    if a > b { a } else { b }
}

fn place<T>(items: &[T], wanted: &T) -> Option<usize>
where
    T: PartialEq,
{
    for (at, item) in items.iter().enumerate() {
        if item == wanted {
            return Some(at);
        }
    }
    None
}

fn tail<T: Clone>(items: &[T], n: usize) -> Vec<T> {
    if n == 0 {
        return items.to_vec();
    }
    tail(&items[1..], n - 1)
}

pub fn best(a: Rank, level: u8, letter: char) -> (Rank, u8, char) {
    let other = Rank { level, order: 0 };
    (larger(a, other), larger(a.level, 7), larger(letter, 'm'))
}

pub fn places(xs: &[i64], text: &str) -> (Option<usize>, Option<usize>) {
    let letters: Vec<char> = text.chars().collect();
    (place(xs, &1), place(&letters, &'a'))
}

pub fn shorter(xs: &[u8], n: usize) -> Vec<u8> {
    tail(xs, n)
}

pub fn count_of<T: Eq>(items: &[T], wanted: &T) -> usize {
    items.iter().filter(|item| *item == wanted).count()
}
