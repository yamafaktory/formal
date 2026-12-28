use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq)]
pub struct Shelf {
    pub rows: Vec<Vec<u8>>,
    pub top: Option<u8>,
    pub counts: BTreeMap<u8, u8>,
}

impl Shelf {
    pub fn stack(&mut self, item: u8) -> usize {
        match self.rows.last_mut() {
            Some(row) if row.len() < 2 => row.push(item),
            _ => self.rows.push(vec![item]),
        }
        if let Some(top) = self.top.as_mut() {
            *top += item;
        }
        *self.counts.entry(item).or_insert(3) += self.counts.len() as u8;
        self.rows.len()
    }

    pub fn halve(&mut self) {
        for (at, row) in self.rows.iter_mut().enumerate() {
            if at == 1 {
                continue;
            }
            for item in row.iter_mut() {
                *item /= 2;
                if *item == 0 {
                    break;
                }
            }
            row.push(at as u8);
        }
        if let Some(top) = &mut self.top {
            bump(top);
        }
        if let Some(count) = self.counts.get_mut(&1) {
            *count = 9;
        }
    }
}

fn bump(n: &mut u8) {
    *n = 250 / *n;
}

pub fn shelved(items: &[u8], top: Option<u8>) -> (Vec<Vec<u8>>, Option<u8>, Vec<(u8, u8)>) {
    let mut shelf = Shelf {
        rows: Vec::new(),
        top,
        counts: BTreeMap::new(),
    };
    for item in items {
        shelf.stack(*item);
    }
    shelf.halve();
    (shelf.rows, shelf.top, shelf.counts.into_iter().collect())
}

pub fn grouped_by_half(items: &[u8]) -> Vec<(u8, Vec<u8>)> {
    let mut groups: BTreeMap<u8, Vec<u8>> = BTreeMap::new();
    for item in items {
        groups.entry(item / 2).or_default().push(*item);
    }
    let first = groups.entry(7).or_insert_with(|| vec![1]);
    first.push(2);
    let again = &mut *first;
    again.push(3);
    groups.into_iter().collect()
}

pub fn ends_changed(items: Vec<u8>, n: u8) -> Vec<u8> {
    let mut items = items;
    if let Some(last) = items.last_mut() {
        *last += n;
    }
    *items.first_mut().unwrap() = n;
    let second = &mut items[1];
    *second -= 1;
    items
}

pub fn drained(rows: Vec<Vec<u8>>) -> (Vec<u8>, usize) {
    let mut rows = rows;
    let mut seen = Vec::new();
    for row in &mut rows {
        if let Some(item) = row.pop() {
            seen.push(item);
        }
        row.retain(|item| *item > 1);
    }
    let Some(last) = rows.last_mut() else {
        return (seen, 0);
    };
    last.push(1);
    let n = last.len();
    (seen, n + rows.iter().map(Vec::len).sum::<usize>())
}
