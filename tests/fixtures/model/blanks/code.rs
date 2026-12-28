#[derive(Clone, Copy, Default)]
struct Cell<V> {
    key: u32,
    value: V,
}

struct Table<V> {
    used: i32,
    fill: i32,
    mask: i32,
    cells: Option<Vec<Cell<V>>>,
}

impl<V> Default for Table<V>
where
    V: Default + Clone + Eq,
{
    fn default() -> Self {
        Self {
            used: 0,
            fill: 0,
            mask: -1,
            cells: None,
        }
    }
}

impl<V> Table<V>
where
    V: Default + Clone + Eq + Copy,
{
    fn read_at(&self, key: u32) -> V {
        self.cells
            .as_ref()
            .map_or_else(|| Default::default(), |cells| cells[self.seek(key)].value)
    }

    fn allot(&mut self) {
        self.mask = 4 - 1;
        self.cells = Some(vec![Cell::default(); 4]);
    }

    fn seek(&self, key: u32) -> usize {
        let mut i = key as usize & self.mask as usize;
        let cells = self.cells.as_ref().expect("cells");
        for _ in 0..9 {
            if cells[i].value == Default::default() || cells[i].key == key {
                return i;
            }
            i = (i * 5 + key as usize + 1) & self.mask as usize;
        }
        i
    }

    fn write_at(&mut self, key: u32, value: V) {
        if self.cells.is_none() {
            self.allot();
        }
        let i = self.seek(key);
        if self.cells.as_ref().expect("cells")[i].value == Default::default() {
            self.fill += 1;
            self.used += 1;
        }
        let cell = &mut self.cells.as_mut().expect("cells")[i];
        cell.key = key;
        cell.value = value;
    }

    fn renew(&mut self) -> usize {
        let old = std::mem::replace(
            self.cells.as_mut().expect("cells"),
            vec![Cell::<V>::default(); 8],
        );
        self.mask = 7;
        for cell in old {
            if cell.value != Default::default() {
                let i = self.seek(cell.key);
                let new = &mut self.cells.as_mut().expect("cells")[i];
                new.key = cell.key;
                new.value = cell.value;
                self.used -= 1;
            }
        }
        self.cells.as_ref().map_or(0, Vec::len)
    }
}

pub fn tabled(keys: &[u32], asked: u32) -> (u8, i32, i32, usize) {
    let mut table = Table::<u8>::default();
    let before = table.read_at(asked);
    for (at, key) in keys.iter().enumerate() {
        table.write_at(*key, at as u8 + before + 1);
    }
    let size = table.renew();
    (table.read_at(asked), table.used, table.fill, size)
}

pub fn fits_in(n: i64) -> (Option<u8>, bool, i32) {
    let small = u8::try_from(n).ok();
    let tested = usize::try_from(n).is_err();
    (small, tested, i32::try_from(n).expect("a small number"))
}

fn alike<T: Default + PartialEq>(items: &[T]) -> usize {
    items.iter().filter(|item| **item == T::default()).count()
}

pub fn blanks_in(items: &[u8], texts: &[String]) -> (usize, usize) {
    let table: [[u8; 2]; 3] = Default::default();
    (alike(items) + table.len(), alike(texts))
}

fn step_on(i: &mut usize) -> usize {
    *i += 1;
    *i
}

pub fn once_each(rows: Vec<Vec<u8>>) -> (Vec<Vec<u8>>, usize) {
    let mut rows = rows;
    let mut i = 0;
    rows[step_on(&mut i)].reverse();
    rows[step_on(&mut i) - 1].push(5);
    (rows, i)
}
