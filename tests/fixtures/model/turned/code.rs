#[derive(Debug, Clone, PartialEq)]
pub enum Low {
    Bad(u8),
    Short,
}

#[derive(Debug, Clone, PartialEq)]
pub enum High {
    Low(Low),
    Full,
}

impl From<Low> for High {
    fn from(low: Low) -> Self {
        High::Low(low)
    }
}

impl From<u8> for High {
    fn from(n: u8) -> High {
        if n == 0 {
            High::Full
        } else {
            High::Low(Low::Bad(100 / (n - 1)))
        }
    }
}

pub struct Symbol(u8);

impl From<Symbol> for u8 {
    fn from(symbol: Symbol) -> u8 {
        symbol.0 / 2
    }
}

fn floor_of(n: u8) -> Result<u8, Low> {
    match n {
        10.. => Err(Low::Bad(n)),
        3 => Err(Low::Short),
        _ => Ok(n),
    }
}

pub struct Step {
    pub by: u8,
}

impl Step {
    pub fn floor_of(&self, n: u8) -> Result<u8, Low> {
        floor_of(n / self.by)
    }
}

pub fn lifted_up(n: u8) -> Result<u8, High> {
    let held = floor_of(n)?;
    if held == 4 {
        return Err(Low::Short.into());
    }
    if held < 3 {
        return Err(held.into());
    }
    Ok(held)
}

pub fn turned_into(n: u8) -> (High, u8, u64) {
    let wide: u64 = n.into();
    (High::from(n), u8::from(Symbol(n)), wide * 300)
}

fn run_on<G>(mut step: G, n: &mut u8) -> u8
where
    G: FnMut(&mut u8) -> u8,
{
    let first = step(n);
    first + *n
}

pub fn ignored(n: u8) -> u8 {
    let mut n = n;
    run_on(|_| 4, &mut n)
}

pub fn method_first(n: u8, by: u8) -> Result<u8, Low> {
    Step { by }.floor_of(n)
}
