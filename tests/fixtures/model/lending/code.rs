#[derive(Clone)]
pub struct Item {
    pub id: u8,
    pub count: u8,
}

#[derive(Clone)]
pub struct Shelf {
    pub size: u8,
    pub bytes: Vec<u8>,
    pub items: Vec<Item>,
    pub best: Option<u8>,
}

impl Shelf {
    pub fn size_mut(&mut self) -> &mut u8 {
        &mut self.size
    }

    pub fn byte_mut(&mut self, at: usize) -> Option<&mut u8> {
        self.bytes.get_mut(at)
    }

    pub fn item_mut(&mut self, id: u8) -> Option<&mut Item> {
        self.items.iter_mut().find(|item| item.id == id)
    }

    pub fn scanned_mut(&mut self, id: u8) -> Result<&mut Item, u8> {
        for item in self.items.iter_mut() {
            item.count = item.count.wrapping_add(1);
            if item.id == id {
                return Ok(item);
            }
        }
        Err(id)
    }

    pub fn either_mut(&mut self, first: bool) -> &mut u8 {
        if first {
            &mut self.size
        } else {
            self.size = self.size.wrapping_add(1);
            &mut self.bytes[0]
        }
    }

    pub fn raised_mut(&mut self) -> Option<&mut u8> {
        let last = self.bytes.last_mut()?;
        *last = last.wrapping_mul(3);
        Some(last)
    }

    pub fn through_mut(&mut self, at: usize) -> Option<&mut u8> {
        self.size = 9;
        self.byte_mut(at)
    }

    pub fn parts_mut(&mut self) -> (&mut u8, &mut Vec<u8>) {
        self.bytes.push(4);
        (&mut self.size, &mut self.bytes)
    }

    pub fn best_mut(&mut self) -> Result<&mut u8, u8> {
        self.best.as_mut().ok_or(self.size)
    }
}
