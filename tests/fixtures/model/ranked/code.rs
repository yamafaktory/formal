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

struct Grade;

impl Grade {
    const LOW: u8 = 3;
    const TOP: u8 = Self::LOW * 7;
}

pub fn graded(n: u8) -> u16 {
    match n {
        Grade::LOW => 1,
        Grade::TOP => 2,
        _ if n > Grade::TOP => 3,
        _ => 4,
    }
}

pub fn stepped(n: u8) -> u16 {
    enum Step {
        Even(u8),
        Odd,
    }
    use Step::*;
    let mut step = if n % 2 == 0 { Even(n) } else { Odd };
    let mut sum = 0u16;
    while sum < 40 {
        const ADD: u16 = 9;
        sum += ADD;
        step = match step {
            Even(k) if k > 6 => Even(k - 5),
            Even(_) => return sum,
            Odd => Even(20),
        };
    }
    sum + 1
}

fn put(room: &mut [u8], n: u8) -> usize {
    let far = usize::from(n % 4) + 1;
    room[..far].fill(n);
    far
}

fn fill_all(room: &mut [u8], first: u8) -> u16 {
    let mut rest = room;
    let mut turns = 0;
    let mut n = first;
    while !rest.is_empty() {
        rest[0] = 1;
        let far = put(rest, n);
        rest = &mut rest[far..];
        n /= 3;
        turns += 1;
    }
    turns
}

pub fn filled_forward(n: u8) -> u16 {
    let mut room = [0u8; 9];
    let turns = fill_all(&mut room, n);
    let mut sum = turns * 1000;
    for (at, held) in room.iter().enumerate() {
        sum += u16::from(*held) * (at as u16 + 1);
    }
    sum
}
