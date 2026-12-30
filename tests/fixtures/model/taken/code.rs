#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Spot {
    pub x: i32,
    pub y: i32,
}

pub fn second_word((_, word): (usize, &str)) -> &str {
    word
}

pub fn lowest(Spot { x, y: other }: Spot, _: u8, [a, b]: [i32; 2]) -> i32 {
    x.min(other).min(a / 2).min(b)
}

pub fn first_of(&(a, (b, _)): &(u8, (u8, bool)), n: u8) -> u8 {
    let a = a / 2;
    if n > a { b } else { a }
}

pub fn passed_on(text: &str, x: i32) -> (usize, i32, u8) {
    (
        second_word((3, text)).len(),
        lowest(Spot { x, y: 4 }, 0, [x, 9]),
        first_of(&(6, (7, true)), 3),
    )
}
