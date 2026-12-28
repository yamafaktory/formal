pub type Checked<T> = Result<T, String>;

const WEIGHTS: [u32; 4] = [8, 4, 2, 1];

pub fn weighed(bits: [u8; 4]) -> u32 {
    let mut sum = 0;
    for i in 0..4 {
        if bits[i] == 1 {
            sum += WEIGHTS[i];
        }
    }
    sum
}

pub fn mixed(state: [u8; 3], n: u8) -> [u8; 3] {
    let mut state = state;
    for item in 0..3 {
        state[item] ^= n;
    }
    state[usize::from(n % 4)] = 9;
    state
}

pub fn padded<S: AsRef<str>>(text: S, size: u8) -> String {
    let mut held = text.as_ref().to_string();
    while held.len() < usize::from(size % 9) {
        held.push('.');
    }
    held
}

pub fn checksum<T>(data: T) -> u8
where
    T: AsRef<[u8]> + Copy,
{
    let mut sum: u8 = 0;
    for byte in data.as_ref() {
        sum = sum.wrapping_mul(31).wrapping_add(*byte);
    }
    sum
}

pub fn halved(n: u32) -> Checked<u32> {
    if n % 2 == 1 {
        return Err(format!("{n} is odd"));
    }
    Ok(n / 2)
}

pub fn greeted(name: impl Into<String>) -> String {
    let mut held: String = name.into();
    held.push('!');
    held
}

pub fn share(total: u32, parts: u32) -> u32 {
    assert!(parts > 0, "no parts for {total}");
    assert_ne!(total, 7);
    let each = total / parts;
    debug_assert!(each <= total);
    assert_eq!(each * parts, total, "{total} does not split");
    each
}
