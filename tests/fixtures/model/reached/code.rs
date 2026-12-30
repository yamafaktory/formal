#[derive(Debug, Clone, Default, PartialEq)]
pub struct Place {
    pub line: u32,
    pub on: bool,
}

pub fn first_large(items: &[u8], n: u8) -> Option<u8> {
    items.iter().map(|item| 100 / item).find(|item| *item > n)
}

pub fn first_kept(items: &[u8], n: u8) -> Option<u8> {
    items.iter().filter(|item| **item / n > 1).copied().next()
}

pub fn any_after(items: &[u8], n: u8) -> (bool, bool) {
    (
        items
            .iter()
            .filter(|item| **item > 1)
            .map(|item| item - n)
            .any(|item| item == 1),
        items.iter().map(|item| item - n).all(|item| 10 / item > 2),
    )
}

pub fn looked_up(items: &[u8], places: &[usize]) -> Option<usize> {
    places
        .iter()
        .filter_map(|at| if *at > 9 { None } else { Some(items[*at]) })
        .map(usize::from)
        .find_map(|item| if item > 2 { Some(item / 2) } else { None })
}

pub fn flattened(items: Option<Option<u8>>, on: bool) -> (Option<u8>, Option<usize>) {
    let held = on.then(|| items.flatten().map(usize::from)).flatten();
    (items.flatten(), held)
}

pub fn defaults(place: Option<Place>, held: Result<u8, String>) -> (Place, u8, u8) {
    (
        place.clone().unwrap_or_default(),
        held.clone().unwrap_or_default(),
        place.map(|place| (place.on, 4u8)).unwrap_or_default().1,
    )
}

pub fn both_sums(items: &[u8], other: &[u8]) -> (u32, usize) {
    let (mut sum, mut same) = (0u32, 0);
    items.iter().for_each(|item| sum += u32::from(*item));
    items.iter().for_each(|item| {
        other.iter().for_each(|held| {
            if item == held {
                same += 1;
            }
        });
    });
    (sum, same)
}

pub fn numbered_large(items: &[u8], item: u8) -> (Vec<u8>, u8) {
    let mut n = 250u8;
    let kept = items
        .iter()
        .filter(|item| **item > 2)
        .map(|held| {
            n += 2;
            held / 2 + item
        })
        .collect();
    (kept, n)
}

pub fn first_met(items: &[u8], k: u8) -> (Option<u8>, usize) {
    let mut n = 0;
    let found = items.iter().find_map(|item| {
        n += 1;
        if *item > k { Some(item - k) } else { None }
    });
    (found, n)
}

pub fn has_twice(items: &[u8]) -> (bool, usize) {
    let mut seen = Vec::new();
    let twice = items.iter().any(|item| {
        let old = seen.contains(item);
        seen.push(*item);
        old
    });
    (twice, seen.len())
}

pub fn rising(items: &[u8]) -> (bool, u8, usize) {
    let (mut last, mut met) = (0u8, 0);
    let held = items.iter().all(|item| {
        let up = *item >= last;
        last = *item;
        up
    });
    let counted = items
        .iter()
        .filter(|item| {
            met += 1;
            **item > met
        })
        .count();
    (held, last, counted)
}

pub fn shared_out(items: &[u8]) -> Option<u8> {
    let mut n = 0u8;
    items
        .iter()
        .map(|item| {
            n += 1;
            item / n
        })
        .find(|item| *item > 2)
}
