pub struct Meter {
    pub total: u8,
}

impl Meter {
    async fn lift(&mut self, by: u8) -> u8 {
        self.total = self.total.wrapping_add(by);
        self.total
    }
}

async fn halved(n: u8) -> u8 {
    n / 2
}

async fn checked_down(n: u8) -> Result<u8, u8> {
    if n > 9 {
        return Err(n);
    }
    10u8.checked_div(n).ok_or(0)
}

pub async fn one_by_one(n: u8, v: [u8; 3]) -> (u8, u8) {
    let mut meter = Meter { total: n };
    let first = meter.lift(3).await;
    for x in v {
        if meter.lift(x).await > 200 {
            break;
        }
    }
    (first, meter.total)
}

pub async fn kept_futures(n: u8) -> (u8, u8) {
    let first = halved(n);
    let second = halved(n ^ 255);
    let late = second.await;
    (late, first.await)
}

pub async fn both(n: u8) -> (u8, u8) {
    let (a, b) = tokio::join!(halved(n), async { n % 7 });
    (b, a)
}

pub async fn tried(n: u8) -> Result<u8, u8> {
    let held: Result<u8, u8> = async {
        let x = checked_down(n).await?;
        if x == 5 {
            return Ok(100);
        }
        Ok(x + 1)
    }
    .await;
    let again = checked_down(held?.min(9)).await?;
    Ok(again ^ n)
}

pub async fn downward(n: u8) -> u8 {
    if n == 0 {
        return 1;
    }
    Box::pin(downward(n / 3)).await + 1
}

pub async fn copied(n: u8) -> (u8, u8) {
    let k = n / 2;
    let held = async move { k + 1 }.await;
    (held, k)
}
