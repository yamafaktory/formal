use std::{
    cmp,
    mem,
};

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Options {
    pub strict: bool,
    pub depth: usize,
    pub name: String,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct Reader {
    pub options: Options,
    pub held: Vec<u8>,
    pub last: Option<u8>,
}

impl Options {
    pub fn strict(&mut self, strict: bool) -> &mut Self {
        self.strict = strict;
        self
    }

    pub fn depth(&mut self, depth: usize) -> &mut Self {
        if depth > self.depth {
            self.depth = depth;
        }
        self
    }
}

impl Reader {
    pub fn feed(&mut self, byte: u8) -> Vec<u8> {
        if byte == 0 {
            self.last = None;
            return mem::take(&mut self.held);
        }
        self.held.push(byte);
        let before = mem::replace(&mut self.last, Some(byte));
        before.into_iter().collect()
    }
}

pub fn set_up(name: &str, depth: usize) -> Options {
    let mut options = Options::default();
    options.depth(depth);
    options.strict(name.is_empty());
    options.depth(cmp::min(depth, 4));
    options.name = name.to_string();
    options
}

pub fn fed(bytes: &[u8]) -> (Vec<u8>, Reader) {
    let mut reader = Reader::default();
    let mut out = Vec::new();
    for byte in bytes {
        out.extend(reader.feed(*byte));
    }
    (out, reader)
}

pub fn exchanged(a: i64, b: i64, items: &[i64]) -> (i64, i64, Vec<i64>) {
    let (mut low, mut high) = (a, b);
    if low > high {
        mem::swap(&mut low, &mut high);
    }
    let mut kept = items.to_vec();
    if let Some(first) = kept.first().copied() {
        kept[0] = cmp::max(first, low);
    }
    let old = mem::replace(&mut high, std::cmp::min(b, 100));
    (low, old, kept)
}
