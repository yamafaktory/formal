#[derive(Clone, Debug, PartialEq)]
pub struct Meter {
    pub total: i32,
    pub seen: Vec<i64>,
}

impl Meter {
    fn add(&mut self, n: i32) -> i32 {
        self.total += n;
        self.seen.push(i64::from(n) + self.seen.len() as i64);
        self.total
    }

    pub fn twice(&mut self, n: i32) -> bool {
        let first = self.add(n);
        first - self.add(-1) > self.total
    }

    pub fn settle(mut self, most: i32) -> Self {
        limit(&mut self.total, most);
        if self.total == most {
            self.seen[0] = 1;
        }
        self
    }
}

fn limit(n: &mut i32, most: i32) {
    if *n <= most {
        return;
    }
    *n = most;
}

pub fn drain(xs: &mut Vec<i64>, n: &mut i32) -> Option<i64> {
    *n -= 1;
    let last = xs.last()?;
    let old = *last;
    xs[0] += old;
    limit(n, 1);
    Some(old)
}
