#[derive(Clone, Debug, PartialEq)]
pub enum Wrong {
    Empty,
    Digit(u8),
}

fn digit(byte: u8) -> Result<u8, Wrong> {
    if byte.is_ascii_digit() {
        Ok(byte - b'0')
    } else {
        Err(Wrong::Digit(byte))
    }
}

pub fn decimal(bytes: &[u8]) -> Result<u16, Wrong> {
    if bytes.is_empty() {
        return Err(Wrong::Empty);
    }
    let mut total: u16 = 0;
    for byte in bytes {
        total = total * 10 + u16::from(digit(*byte)?);
    }
    Ok(total)
}

pub fn either(held: Result<i8, u8>, other: Option<i8>) -> Result<i8, bool> {
    match held {
        Ok(3) => Err(true),
        Ok(n) if n > 5 => Ok(n - 1),
        Ok(_) => other.ok_or(false),
        Err(n) => Ok(digit(n).unwrap() as i8),
    }
}

pub fn count(bytes: &mut Vec<u8>, seen: &mut u8) -> Result<(), Wrong> {
    let last = bytes.last().ok_or(Wrong::Empty)?;
    *seen += 1;
    let value = digit(*last)?;
    bytes.push(value);
    Ok(())
}
