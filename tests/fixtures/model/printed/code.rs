use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tone {
    Low(u8),
    High { by: i32 },
    Off,
}

impl fmt::Display for Tone {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Tone::Low(n) if matches!(n, 0..=9 | 20) => write!(f, "low {n}")?,
            Tone::Low(n) => writeln!(f, "{}!", n)?,
            Tone::High { by } => {
                f.write_str("high")?;
                f.write_char(' ')?;
                write!(f, "{by}")?;
            }
            Tone::Off => return Ok(()),
        }
        f.write_str(".")
    }
}

use std::fmt::Write;

pub fn table(xs: &[i64], wide: u8) -> String {
    let mut held = String::new();
    for (at, x) in xs.iter().enumerate() {
        if matches!(x, i64::MIN..=-1) {
            continue;
        }
        write!(held, "{at}:{x}").unwrap();
        held.push_str(&"-".repeat(usize::from(wide % 4)));
    }
    let _ = writeln!(held);
    held
}

pub fn halves(text: &str, at: usize) -> (String, String) {
    let (left, right) = text.split_at(at);
    let last = right.rsplit('/').next().unwrap_or("none");
    (left.to_string(), last.to_string())
}

pub fn ends(xs: &[i64]) -> Option<i64> {
    let (first, rest) = xs.split_first()?;
    let (last, middle) = rest.split_last()?;
    let (left, right) = middle.split_at(middle.len() / 2);
    let more = left.repeat(2).len() == right.len();
    Some(if more { *first } else { *last })
}
