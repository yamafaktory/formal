pub struct Tape<'a> {
    pub cells: &'a mut Vec<u8>,
    pub moves: u8,
}

pub struct Pen<'a>(pub &'a mut u8);

pub fn grow(cells: &mut Vec<u8>, by: u8) {
    cells.push(by);
    cells.insert(0, by / 2);
}

impl<'a> Tape<'a> {
    pub fn opened(cells: &'a mut Vec<u8>, moves: u8) -> Self {
        cells.truncate(3);
        Self { cells, moves }
    }

    pub fn wrote(&mut self, byte: u8) {
        self.cells[0] = byte;
        *self.cells.last_mut().unwrap() ^= 5;
        self.moves += 1;
    }

    pub fn grown(&mut self, by: u8) -> usize {
        grow(self.cells, by);
        grow(&mut *self.cells, 9);
        self.cells.len()
    }

    pub fn ended(self) -> usize {
        self.cells.push(3);
        self.cells.len() + usize::from(self.moves)
    }

    pub fn nested(&mut self) -> Tape<'_> {
        self.moves += 2;
        Tape {
            cells: self.cells,
            moves: 9,
        }
    }

    pub fn first_cell(&mut self) -> Option<&mut u8> {
        self.cells.first_mut()
    }

    pub fn emptied(&mut self) -> Vec<u8> {
        self.moves = 0;
        std::mem::take(self.cells)
    }
}

impl Pen<'_> {
    pub fn drew(&mut self, more: u8) -> u8 {
        let before = *self.0;
        *self.0 += more;
        before
    }
}
