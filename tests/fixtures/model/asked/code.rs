use std::ops::{
    BitAnd,
    Shl,
    Shr,
};

#[derive(Debug, Clone, PartialEq)]
pub struct Even(u8);

impl TryFrom<u8> for Even {
    type Error = u8;

    fn try_from(n: u8) -> Result<Even, u8> {
        if n % 2 == 0 { Ok(Even(n)) } else { Err(n) }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Fault {
    Small,
    Odd(usize, u8),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Bench {
    pub rows: Vec<Vec<u8>>,
    pub top: Option<u8>,
}

impl Bench {
    fn lay(&mut self, n: u8) -> Result<(), String> {
        self.rows
            .last_mut()
            .ok_or_else(|| format!("no row for {n}"))?
            .push(n);
        *self.top.as_mut().ok_or("no top".to_string())? = 100 / n;
        Ok(())
    }
}

pub fn laid_on(
    rows: Vec<Vec<u8>>,
    top: Option<u8>,
    n: u8,
) -> (Result<(), String>, Vec<Vec<u8>>, Option<u8>) {
    let mut bench = Bench { rows, top };
    let done = bench.lay(n);
    (done, bench.rows, bench.top)
}

pub fn step_down(v: &mut Vec<u8>, i: usize) -> Option<u8> {
    *v.get_mut(i)? += 1;
    let last = v.last_mut()?;
    *last -= 1;
    v.first().copied()
}

fn read_word(s: &[u8]) -> u32 {
    u32::from_be_bytes(s[..4].try_into().unwrap())
}

const TABLE: &[u8; 16] = b"0123456789abcdef";

fn write_hex(input: &[u8], output: &mut [u8]) -> Result<usize, Fault> {
    let mut at = 0;
    for byte in input {
        for shift in [4_u8, 0] {
            *output.get_mut(at).ok_or(Fault::Small)? = TABLE[byte.shr(shift).bitand(15) as usize];
            at += 1;
        }
    }
    Ok(at)
}

fn read_hex(input: &[u8], output: &mut [u8]) -> Result<usize, Fault> {
    let mut left: u32 = 0;
    for (at, byte) in input.iter().enumerate() {
        let found = TABLE.iter().position(|held| held == byte);
        let digit = found.ok_or(Fault::Odd(at, *byte))? as u32;
        left |= digit.shl(28 - 4 * (at as u32 % 8));
        if at % 8 == 7 {
            let end = at / 2 + 1;
            if output.len() < end {
                return Err(Fault::Small);
            }
            output[end - 4..end].copy_from_slice(&left.to_be_bytes()[..4]);
            left = 0;
        }
    }
    Ok(input.len() / 2)
}

pub fn hex_and_back(input: [u8; 4], size: usize) -> (Result<usize, Fault>, Vec<u8>, bool, u32) {
    let mut text = vec![0; 8];
    let written = write_hex(&input, &mut text[..8 - size % 3]);
    let mut back = [0; 4];
    let same = read_hex(&text, &mut back) == Ok(4) && back == input;
    (written, text, same, read_word(&input))
}

const MARKS: &[u8; 5] = b"\x00\xff\\\"\n";
static VERBS: [&[u8]; 3] = [b"GET ", b"POST ", br"\n "];

pub fn byte_texts(input: &[u8], n: usize) -> (usize, u8, bool, Vec<u8>) {
    let marked = MARKS[n % 5];
    let mut kind = match input {
        b"GET" => 1,
        b"" => 2,
        [b'P', b'O', ..] => 3,
        _ => 4,
    };
    let mut line = VERBS[n % 3].to_vec();
    line.extend_from_slice(input);
    line.push(marked);
    if let Some(rest) = line.strip_prefix(b"GET ") {
        kind += 10 * rest.len();
    }
    if line.strip_suffix(b"\xff").is_some() {
        kind += 100;
    }
    (
        kind,
        b"xyz"[n % 3],
        &line[..2] == b"PO" || line.ends_with(b"\n"),
        line,
    )
}

pub fn named_input(input: (u8, u8), other: u8) -> (u8, u8, u8) {
    (input.0, input.1, other)
}
