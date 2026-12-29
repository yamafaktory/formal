pub struct Unit<S> {
    pub cells: S,
}

impl<S> Unit<S>
where
    S: AsRef<[u8]> + AsMut<[u8]>,
{
    pub fn bit(&self, at: usize) -> bool {
        let byte = self.cells.as_ref()[at / 8];
        byte & (1 << (at % 8)) != 0
    }

    pub fn turn(&mut self, at: usize, on: bool) {
        let mask = 1u8 << (at % 8);
        let byte = &mut self.cells.as_mut()[at / 8];
        if on {
            *byte |= mask;
        } else {
            *byte &= !mask;
        }
    }
}

pub struct Header {
    pub flags: Unit<[u8; 2usize]>,
    pub kind: u8,
}

impl Header {
    pub fn is_lit(&self, at: usize) -> bool {
        self.flags.bit(at)
    }

    pub fn light(&mut self, at: usize, on: bool) {
        self.flags.turn(at, on);
    }
}

pub fn stamped(mut cells: Vec<u8>, at: usize) -> Vec<u8> {
    cells.as_mut_slice()[at] = 7;
    cells
}
