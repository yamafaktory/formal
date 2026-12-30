pub struct Tally {
    pub count: u8,
}

impl Tally {
    fn up(&mut self) -> Option<u8> {
        self.count = self.count.wrapping_add(1);
        Some(self.count)
    }
}

pub fn two_taken(items: &[u8], count: u8) -> (u8, Vec<u8>) {
    let mut items = items.to_vec();
    if let Some(a) = items.pop()
        && a > count
        && let Some(b) = items.pop()
    {
        return (a.wrapping_sub(b), items);
    }
    (0, items)
}

pub fn counted_up(items: &[u8], count: u8) -> u8 {
    let mut tally = Tally { count };
    if let Some(a) = tally.up()
        && let Some(b) = tally.up()
        && b > 9
    {
        return a.wrapping_add(tally.count);
    }
    tally.count.wrapping_add(items.len() as u8)
}

pub fn rest_marked(items: &[u8], count: u8) -> Vec<u8> {
    let mut items = items.to_vec();
    for item in &mut items[1..] {
        *item = item.wrapping_add(count);
    }
    items
}

pub fn row_marked(items: &[u8], count: u8) -> Vec<u8> {
    let mut rows = vec![items.to_vec(), vec![count]];
    for item in rows[0].iter_mut() {
        *item = count;
    }
    rows.concat()
}

pub fn left_after(items: &[u8], count: u8) -> (u8, usize) {
    let mut rest = items.iter();
    let mut seen = 0u8;
    for item in &mut rest {
        if *item == count {
            break;
        }
        seen = seen.wrapping_add(1);
    }
    (seen, rest.count())
}

pub fn added_late(items: &[u8], count: u8) -> (Vec<u8>, usize) {
    let mut items = items.to_vec();
    let mut at = 0;
    items[at] += {
        at += 1;
        count
    };
    (items, at)
}

pub fn turned_back(items: &[u8], count: u8) -> Vec<u8> {
    let mut items = items.to_vec();
    items.rotate_right(usize::from(count));
    items
}
