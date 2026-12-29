//! Types named by a path, with a default type, with a type that no field holds, and with a constant.

use std::marker::PhantomData;

pub mod io {
    use std::result;

    #[derive(Debug, PartialEq)]
    pub struct Errno(pub u8);

    pub struct Range {
        pub low: u8,
        pub high: u8,
    }

    pub mod inner {
        pub struct Wrapped(pub u8);
    }

    pub type Result<T> = result::Result<T, Errno>;

    pub fn half(n: u8) -> Result<u8> {
        if n % 2 == 1 { Err(Errno(n)) } else { Ok(n / 2) }
    }
}

pub struct Tagged<T, F = u16> {
    held: T,
    more: Option<F>,
    kind: PhantomData<(T, F)>,
}

pub struct Unit<T: ?Sized> {
    size: u8,
    kind: PhantomData<T>,
}

impl<T: ?Sized> Unit<T> {
    pub fn new(size: u8) -> Self {
        Unit {
            size,
            kind: PhantomData,
        }
    }

    pub fn twice(&self) -> u8 {
        self.size.wrapping_mul(2)
    }
}

pub fn quarter(n: u8) -> u8 {
    let whole = |n: u8| -> io::Result<u8> { io::half(io::half(n)?) };
    match whole(n) {
        Ok(held) => held,
        Err(io::Errno(why)) => why.wrapping_add(100),
    }
}

pub fn quartered(n: u8) -> u8 {
    fn twice(n: u8) -> io::Result<u8> {
        let once = io::half(n)?;
        io::half(once)
    }
    match twice(n) {
        Ok(held) => held,
        Err(io::Errno(why)) => why.wrapping_add(100),
    }
}

pub fn spread_out(n: u8) -> u8 {
    let held = io::Range {
        low: n / 2,
        high: n,
    };
    let io::Range { low, high } = held;
    high - low
}

pub fn wrapped_path(n: u8) -> u8 {
    let held = Some(n).map(io::inner::Wrapped);
    held.map_or(0, |held| held.0 / 3)
}

pub fn failed(n: u8) -> bool {
    matches!(io::half(n), Err(io::Errno(7))) || io::half(n) == Err(io::Errno(9))
}

pub fn tagged(n: u8) -> u8 {
    fn read(held: &Tagged<u8>) -> u8 {
        held.held / 2 + held.more.map_or(1, |more| (more % 7) as u8)
    }
    read(&Tagged {
        held: n,
        more: Some(500),
        kind: PhantomData,
    })
}

pub fn sized(n: u8) -> u8 {
    let held: Unit<str> = Unit::new(n);
    let other = Unit::<u16>::new(n / 2);
    held.twice() / 2 + other.twice() / 2
}
