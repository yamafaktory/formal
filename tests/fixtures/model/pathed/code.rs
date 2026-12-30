pub trait Unit {
    fn unit() -> Self;

    fn weight(self) -> u32;

    fn known() -> u32 {
        9
    }

    fn doubled(&self) -> u32 {
        Self::known() * 2
    }
}

impl Unit for u8 {
    fn unit() -> u8 {
        1
    }

    fn weight(self) -> u32 {
        u32::from(self) + 3
    }
}

impl Unit for u16 {
    fn unit() -> u16 {
        2
    }

    fn weight(self) -> u32 {
        u32::from(self) * 2
    }

    fn known() -> u32 {
        7
    }
}

pub struct Mark;

pub struct Sealed(());

pub struct Weighed(u32);

impl Mark {
    pub fn weight(self) -> u32 {
        8
    }
}

impl Unit for Mark {
    fn unit() -> Mark {
        Mark
    }

    fn weight(self) -> u32 {
        4
    }
}

impl Sealed {
    fn sealed() -> Self {
        Self(())
    }

    fn opened(self) -> u32 {
        let Self(()) = self;
        5
    }
}

impl Weighed {
    fn of(n: u32) -> Self {
        Self(n)
    }
}

fn unit_weight<T: Unit>(_by: u32) -> u32 {
    T::unit().weight() + T::known()
}

fn first<T: Copy, U>(value: T, _other: U) -> T {
    value
}

pub fn written(n: u32) -> u32 {
    unit_weight::<u8>(n) * 100 + unit_weight::<u16>(n)
}

pub fn through_a_trait(n: u32) -> u32 {
    let short = u16::try_from(n).unwrap_or(u16::max_value());
    let named = <u8 as Unit>::unit().weight();
    (Unit::weight(short) + <u16 as Unit>::known()) * 10 + named
}

pub fn default_weights(n: u32) -> u32 {
    let short = u8::try_from(n).unwrap_or(u8::min_value());
    short.doubled() + 5u16.doubled() + Mark::known()
}

pub fn built(n: u32) -> u32 {
    let kept = first::<u32, _>(Weighed::of(n).0, Mark);
    kept / 2 + Sealed::sealed().opened() + Unit::weight(Mark::unit())
}

fn checked(n: u32) -> Result<(), u32> {
    if n > 9 { Err(n - 9) } else { Ok(()) }
}

pub fn done(n: u32) -> u32 {
    let () = ();
    let first = match checked(n) {
        Ok(()) => 1,
        Err(more) => more,
    };
    if let Some(()) = checked(n / 2).ok() {
        first / 2
    } else {
        first
    }
}
