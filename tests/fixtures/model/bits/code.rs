const MASK: u8 = 0b0011_1100;
const FLAG: i32 = 1 << 5;

pub fn mix(a: u32, b: u32) -> u32 {
    let mut h = a ^ (b >> 3);
    h = (h << 13) | (h >> 19);
    h &= !7;
    h |= b & 0xff;
    h ^= h >> 16;
    h
}

pub fn shifts(a: i32, by: i64) -> i32 {
    (a << by) ^ (a >> by)
}

pub fn masks(a: i8, b: u8, on: bool) -> bool {
    let low = !(a as u8) & MASK;
    let sign = (!a | -8) ^ (a & 5);
    on & (low != b) | (sign < 0) ^ ((b as i32) & FLAG != 0)
}
