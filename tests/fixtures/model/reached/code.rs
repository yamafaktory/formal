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
