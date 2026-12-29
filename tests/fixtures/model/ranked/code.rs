#[derive(Clone, Copy)]
pub enum Act {
    None,
    Run,
    Stop = 9,
    Wait,
}

#[repr(i8)]
#[derive(Clone, Copy)]
pub enum Level {
    Low = -3,
    Mid,
    High = 0x7f,
}

fn chosen(n: u8) -> Act {
    use Act::*;
    match n % 4 {
        0 => None,
        1 => Run,
        2 => Stop,
        _ => Wait,
    }
}

const fn packed_with(act: Act, level: Level) -> u16 {
    ((act as u16) << 8) | (level as u16 & 0xff)
}

pub fn packed(n: u8) -> u16 {
    use Level::*;
    match n {
        0..=3 => packed_with(chosen(n), Low),
        4..=9 => packed_with(Act::None, Mid),
        _ => packed_with(chosen(n), High),
    }
}

pub fn wrapped_level(n: u8) -> u16 {
    let level = if n > 100 { Level::Low } else { Level::Mid };
    level as u16
}

pub fn hidden_none(n: u8) -> u16 {
    use Act::*;
    match chosen(n) {
        None => 1,
        Run => 2,
        other => other as u16,
    }
}

pub fn same_number(n: u8) -> u16 {
    let act = chosen(n);
    let held = &act;
    u16::from(n == Act::Wait as u8) + *held as u16
}
