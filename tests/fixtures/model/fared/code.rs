#[derive(Debug, Clone, PartialEq)]
pub enum Fault {
    Bad(u8),
    Far,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Mark(pub u8);

impl Mark {
    pub fn halved(n: u8) -> Self {
        Mark(n / 2)
    }

    pub fn next(&self) -> u8 {
        self.0 + 1
    }

    pub fn marks(items: &[u8]) -> (Vec<Self>, Vec<Self>) {
        (
            items.iter().copied().map(Self::halved).collect(),
            items.iter().copied().map(Self).collect(),
        )
    }
}

pub fn even_half(n: u8) -> Result<u8, u8> {
    if n % 2 == 0 { Ok(n / 2) } else { Err(n) }
}

pub fn blamed(n: u8) -> Result<u8, Fault> {
    let held = even_half(n).map_err(|why| Fault::Bad(why + 1))?;
    even_half(held)
        .map_err(Fault::Bad)
        .or_else(|why| if n > 9 { Err(Fault::Far) } else { Err(why) })
}

pub fn told_apart(n: u8, k: Option<u8>) -> (Result<u8, u8>, Result<u8, u8>, u8) {
    let held = even_half(n);
    (
        held.and_then(|half| k.ok_or_else(|| half + 200)),
        held.map(|half| half * 3).and(even_half(n / 2)),
        held.map_or(7, |half| half + 1),
    )
}

pub fn weighed_out(n: u8) -> (u8, u8, (bool, bool)) {
    let held = even_half(n);
    (
        held.unwrap_or_else(|why| why + 1),
        held.map_or_else(|why| why / 3, |half| half + 200),
        (
            held.is_ok_and(|half| half > 2),
            held.is_err_and(|why| why > 2),
        ),
    )
}

pub fn turned_over(n: Option<u8>) -> (Result<Option<u8>, u8>, Option<Result<u8, u8>>) {
    let held = n.map(even_half).transpose();
    (held, held.transpose())
}

pub fn coupled(n: Option<u8>, k: Option<u8>) -> (Option<(u8, u8)>, Option<u8>, Option<u8>) {
    (n.zip(k), n.xor(k), n.and(k))
}

pub fn boxed_up(items: &[u8]) -> (Vec<Option<u8>>, Vec<Fault>) {
    (
        items.iter().copied().map(Some).collect(),
        items.iter().copied().map(Fault::Bad).collect(),
    )
}

pub fn next_marks(items: &[Mark]) -> Vec<u8> {
    items.iter().map(Mark::next).collect()
}
