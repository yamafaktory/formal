use std::mem;

type Chunk = u32;

const LEN: usize = 0x80;
const PER: usize = 8 * mem::size_of::<Chunk>();

#[derive(Debug, Clone, PartialEq)]
pub struct Marks {
    pub mask: [Chunk; LEN / PER],
}

impl Marks {
    pub const fn holds(&self, byte: u8) -> bool {
        let chunk = self.mask[byte as usize / PER];
        let mask = 1 << (byte as usize % PER);
        (chunk & mask) != 0
    }

    pub const fn with(&self, byte: u8) -> Self {
        let mut mask = self.mask;
        mask[byte as usize / PER] |= 1 << (byte as usize % PER);
        Self { mask }
    }
}

pub fn marked(marks: &Marks, byte: u8) -> bool {
    marks.holds(byte)
}

pub fn added(marks: &Marks, byte: u8) -> Marks {
    marks.with(byte)
}

pub fn halved_late(n: u8, on: bool) -> u8 {
    let held;
    if on {
        held = n / 2;
    } else {
        held = 7;
    }
    held
}

pub fn trimmed_late(text: &str, on: bool) -> usize {
    let kept;
    let subject = if on {
        kept = text.trim().to_string();
        kept.as_str()
    } else {
        text
    };
    subject.len()
}

pub fn summed_late(items: &[u8], low: u8) -> (u32, u8) {
    let mut total: u32 = 0;
    let last: u8;
    for item in items {
        let part: u32;
        if *item > low {
            part = u32::from(*item);
        } else {
            part = 1;
        }
        total += part;
    }
    last = items.last().copied().unwrap_or(low);
    (total, last)
}

pub fn widths() -> (usize, usize, usize) {
    (
        size_of::<u16>(),
        mem::size_of::<char>(),
        std::mem::size_of::<i128>(),
    )
}
