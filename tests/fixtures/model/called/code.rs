use std::collections::VecDeque;

pub fn chosen_by(v: [u8; 5], n: u8) -> (Vec<Option<u8>>, Option<usize>, usize, Option<usize>) {
    (
        vec![
            v.iter().copied().max_by_key(|x| x % 3),
            v.iter().copied().min_by_key(|x| x % 3),
            v.iter().copied().max_by(|a, b| (a % 4).cmp(&(b % 4))),
            v.iter().copied().min_by(|a, b| b.cmp(a)),
            v.iter().copied().reduce(|a, b| a.wrapping_mul(3) ^ b),
        ],
        v.iter().rposition(|x| *x > n),
        v.partition_point(|x| *x < n),
        v.binary_search(&n).ok(),
    )
}

pub fn parted_by(v: [u8; 5], n: u8) -> (Vec<Vec<u8>>, Vec<Vec<u8>>, Vec<Vec<u8>>, Vec<bool>) {
    (
        vec![
            v.iter().copied().take_while(|x| *x < n).collect(),
            v.iter().copied().skip_while(|x| *x < n).collect(),
            v.iter().map_while(|x| x.checked_sub(1)).collect(),
        ],
        v.split(|x| *x == n).map(|part| part.to_vec()).collect(),
        v.rchunks(2)
            .chain(v.chunk_by(|a, b| a <= b))
            .map(|part| part.to_vec())
            .collect(),
        vec![
            v.is_sorted(),
            v.is_sorted_by_key(|x| x % 2),
            v.iter().eq([n].iter()),
        ],
    )
}

pub fn changed(v: [u8; 5], n: usize) -> (Vec<Vec<u8>>, Vec<u8>) {
    let mut by_order = v.to_vec();
    by_order.sort_by(|a, b| (b % 4).cmp(&(a % 4)));
    let mut left = v.to_vec();
    left.rotate_left(n);
    let mut right = v.to_vec();
    right.rotate_right(n);
    let mut head = v.to_vec();
    let tail = head.split_off(n);
    let mut rest = v.to_vec();
    rest.dedup_by_key(|x| *x / 2);
    let mut taken = v.to_vec();
    let out = taken.swap_remove(n % 5);
    (
        vec![by_order, left, right, head, tail, rest, taken],
        vec![out],
    )
}

pub fn queued(v: [u8; 3], n: u8) -> (Vec<u8>, Option<u8>, Option<u8>) {
    let mut queue: VecDeque<u8> = VecDeque::new();
    for x in v {
        queue.push_back(x);
    }
    queue.push_front(n);
    let front = queue.pop_front();
    if n > 3 {
        queue.pop_back();
    }
    let back = queue.back().copied();
    queue.push_back(front.unwrap_or(1));
    (queue.into_iter().collect(), queue_front(n), back)
}

fn queue_front(n: u8) -> Option<u8> {
    let mut one: std::collections::VecDeque<u8> = std::collections::VecDeque::new();
    one.push_front(n);
    one.front().copied()
}

pub fn put(o: Option<u8>, n: u8) -> (Option<u8>, Option<u8>, Option<u8>) {
    let mut held = o;
    let before = held.replace(n);
    let mut other = o;
    other.insert(n.wrapping_add(1));
    (held, before, other)
}

pub fn edited_text(s: &str, n: usize) -> (Vec<String>, Vec<bool>) {
    let mut a = s.to_string();
    a.insert(n, 'é');
    let mut b = s.to_string();
    b.insert_str(n, "xy");
    let mut c = s.to_string();
    c.truncate(n);
    let mut d = s.to_string();
    d.retain(|c| c != 'a');
    (
        vec![a, b, c, d],
        vec![s.is_char_boundary(n), s.eq_ignore_ascii_case("A1")],
    )
}

pub fn cut_letter(s: &str, n: usize) -> (String, char) {
    let mut s = s.to_string();
    let c = s.remove(n);
    (s, c)
}

pub fn split_up(s: &str) -> (Vec<String>, Vec<String>) {
    let text = format!("{s},b\t{s} ,");
    (
        text.split_terminator(',').map(String::from).collect(),
        text.split_ascii_whitespace().map(String::from).collect(),
    )
}

pub fn letters_of(c: char, n: u32, b: u8) -> (Option<char>, Option<u32>, Vec<bool>, char) {
    (
        char::from_u32(n),
        c.to_digit(n),
        vec![
            c.is_digit(16),
            c.eq_ignore_ascii_case(&'A'),
            b.eq_ignore_ascii_case(&b'a'),
        ],
        char::from(b),
    )
}

pub fn digit_of(n: u32, base: u32) -> Option<char> {
    std::char::from_digit(n, base)
}
