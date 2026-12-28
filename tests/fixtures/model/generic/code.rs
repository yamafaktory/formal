#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Status<T> {
    Done(T),
    Part,
}

impl<T> Status<T> {
    pub fn is_done(&self) -> bool {
        match *self {
            Status::Done(_) => true,
            Status::Part => false,
        }
    }

    pub fn unwrap(self) -> T {
        match self {
            Status::Done(held) => held,
            Status::Part => panic!("no value"),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Pair<T> {
    pub a: T,
    pub b: T,
}

impl<T: Copy> Pair<T> {
    pub fn new(a: T, b: T) -> Self {
        Pair { a, b }
    }

    pub fn swap(&self) -> Pair<T> {
        Self {
            a: self.b,
            b: self.a,
        }
    }
}

pub struct Stack<T> {
    items: Vec<T>,
    least: usize,
}

impl<T: PartialEq> Stack<T> {
    fn new(least: usize) -> Self {
        Stack {
            items: Vec::new(),
            least,
        }
    }

    fn push(&mut self, item: T) {
        if !self.items.contains(&item) {
            self.items.push(item);
        }
    }

    fn len(&self) -> usize {
        self.items.len() + self.least
    }
}

pub struct Label<T: AsRef<str>>(T);

impl<T: AsRef<str>> Label<T> {
    pub fn size(&self) -> usize {
        self.0.as_ref().len()
    }
}

pub fn parted_status(n: u8) -> Status<char> {
    if n > 3 {
        Status::Done('z')
    } else {
        Status::Part
    }
}

pub fn settled(n: u8) -> (char, bool) {
    let same = Status::Done(n) == Status::Done(7) || !parted_status(n).is_done();
    (parted_status(n).unwrap(), same)
}

pub fn swapped(pair: Pair<u8>, c: char) -> (u8, char) {
    (pair.swap().a, Pair::new(c, 'x').swap().a)
}

pub fn stacked(items: &[i64], text: &str) -> (usize, usize) {
    let mut numbers = Stack::new(2);
    for item in items {
        numbers.push(*item);
    }
    let mut letters = Stack::new(0);
    for letter in text.chars() {
        letters.push(letter);
    }
    (numbers.len(), letters.len() + Label(text).size())
}
