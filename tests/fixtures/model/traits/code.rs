pub trait Tall {
    fn tall(&self) -> usize;

    fn twice(&self) -> usize {
        self.tall() * 2
    }
}

impl Tall for str {
    fn tall(&self) -> usize {
        self.len()
    }
}

impl Tall for u8 {
    fn tall(&self) -> usize {
        usize::from(*self) + 1
    }

    fn twice(&self) -> usize {
        7
    }
}

impl Tall for [u8] {
    fn tall(&self) -> usize {
        self.iter().map(|x| x.tall()).sum()
    }
}

pub struct Tree {
    height: usize,
}

impl Tall for Tree {
    fn tall(&self) -> usize {
        self.height
    }
}

pub trait Bump {
    fn bump(&mut self, by: u32);

    fn bump_twice(&mut self) {
        self.bump(2);
        self.bump(5);
    }
}

impl Bump for u32 {
    fn bump(&mut self, by: u32) {
        *self += by;
    }
}

pub fn heights(text: &str, byte: u8, height: usize) -> (usize, usize, usize) {
    let tree = Tree { height };
    (
        text.tall() + text.twice(),
        byte.tall() + byte.twice(),
        tree.tall() + tree.twice(),
    )
}

pub fn summed(bytes: &[u8]) -> usize {
    bytes.tall() + bytes.twice()
}

pub fn bumped(n: u32) -> u32 {
    let mut held = n;
    held.bump_twice();
    held.bump(1);
    held
}
