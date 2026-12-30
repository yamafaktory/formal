pub trait Meter {
    fn read(&self) -> u32;

    fn half(&self) -> u32 {
        self.read() / 2
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Low {
    pub n: u32,
}

#[derive(Debug, Clone, PartialEq)]
pub struct High(pub u32, pub bool);

impl Meter for Low {
    fn read(&self) -> u32 {
        self.n / 3
    }
}

impl Meter for High {
    fn read(&self) -> u32 {
        if self.1 { self.0 } else { 0 }
    }

    fn half(&self) -> u32 {
        self.0 / 4
    }
}

pub struct Bench<M: Meter> {
    meter: M,
    runs: u32,
}

impl<M: Meter> Bench<M> {
    pub fn new(meter: M) -> Self {
        Bench { meter, runs: 0 }
    }

    pub fn run(&mut self) -> u32 {
        self.runs = self.runs.saturating_add(1);
        self.meter.half().saturating_add(self.runs)
    }
}

pub fn largest<M: Meter + ?Sized>(meter: &M, more: u32) -> u32 {
    meter.read().max(more)
}

pub fn measured(n: u32, on: bool) -> (u32, u32, u32) {
    let mut first = Bench::new(High(n, on));
    first.run();
    let mut second = Bench::new(Low { n });
    (first.run(), second.run(), largest(&High(n, on), 2))
}

pub fn letters_in<'a, I: IntoIterator<Item = &'a str>>(words: I) -> usize {
    let mut count = 0;
    for word in words {
        count += word.len();
    }
    count
}

pub fn split_letters(text: &str) -> usize {
    letters_in(text.split(','))
}

pub fn agrees<A, B>(first: A, second: B) -> Option<usize>
where
    A: IntoIterator<Item = u8>,
    B: IntoIterator<Item = u8>,
{
    let (mut first, mut second) = (first.into_iter(), second.into_iter());
    let mut count = 0;
    loop {
        match (first.next(), second.next()) {
            (Some(a), Some(b)) => {
                if a != b {
                    count += 1;
                }
            }
            (None, None) => return Some(count),
            _ => return None,
        }
    }
}
