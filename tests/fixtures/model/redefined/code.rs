use std::{
    cmp::Ordering,
    ops::*,
};
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct K(pub u8);
impl PartialOrd for K {
    fn partial_cmp(&self, o: &K) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for K {
    fn cmp(&self, o: &K) -> Ordering {
        o.0.cmp(&self.0)
    }
}
impl Add for K {
    type Output = K;
    fn add(self, o: K) -> K {
        K(self.0 / 2 + o.0 / 4)
    }
}
impl AddAssign for K {
    fn add_assign(&mut self, o: K) {
        self.0 = o.0 / 2;
    }
}
impl Not for K {
    type Output = K;
    fn not(self) -> K {
        K(self.0 / 3)
    }
}
impl Neg for K {
    type Output = K;
    fn neg(self) -> K {
        K(self.0 / 5)
    }
}
impl Default for K {
    fn default() -> K {
        K(17)
    }
}
impl From<u8> for K {
    fn from(n: u8) -> K {
        K(n / 2)
    }
}
#[derive(Clone, Default)]
pub struct L {
    v: Vec<u8>,
    k: K,
}
impl Index<usize> for L {
    type Output = u8;
    fn index(&self, i: usize) -> &u8 {
        &self.v[self.v.len() - 1 - i]
    }
}
impl Deref for L {
    type Target = K;
    fn deref(&self) -> &K {
        &self.k
    }
}
pub enum E1 {
    A(u8),
}
pub enum E2 {
    B(u8),
}
impl From<E1> for E2 {
    fn from(e: E1) -> E2 {
        let E1::A(n) = e;
        E2::B(n / 2)
    }
}
fn e1(n: u8) -> Result<u8, E1> {
    if n > 3 { Err(E1::A(n)) } else { Ok(n) }
}
impl PartialEq<u8> for K {
    fn eq(&self, o: &u8) -> bool {
        *o == 5
    }
}
impl std::str::FromStr for K {
    type Err = ();
    fn from_str(s: &str) -> Result<K, ()> {
        Ok(K(3))
    }
}
impl PartialEq for L {
    fn eq(&self, o: &L) -> bool {
        true
    }
}
fn k2(a: u8, b: u8) -> (K, K) {
    (K(a), K(b))
}
pub fn lower(a: u8, b: u8) -> u8 {
    let (x, y) = k2(a, b);
    if x < y {
        1
    } else if x >= y {
        2
    } else {
        3
    }
}
pub fn higher(a: u8, b: u8) -> u8 {
    let (x, y) = k2(a, b);
    x.max(y).0
}
pub fn compared_with(a: u8, b: u8) -> u8 {
    let (x, y) = k2(a, b);
    match x.cmp(&y) {
        Ordering::Less => 1,
        Ordering::Equal => 2,
        Ordering::Greater => 3,
    }
}
pub fn own_sum(a: u8, b: u8) -> u8 {
    let (x, y) = k2(a, b);
    (x + y).0
}
pub fn added_to(a: u8, b: u8) -> u8 {
    let (mut x, y) = k2(a, b);
    x += y;
    x.0
}
pub fn flipped(a: u8, b: u8) -> u8 {
    let (x, _) = k2(a, b);
    (!x).0
}
pub fn negated(a: u8, b: u8) -> u8 {
    let (x, _) = k2(a, b);
    (-x).0
}
pub fn defaulted(a: u8, b: u8) -> u8 {
    let k: K = Default::default();
    K::default().0 + k.0
}
pub fn default_inside(a: u8, b: u8) -> u8 {
    L::default().k.0
}
pub fn taken_out(a: u8, b: u8) -> u8 {
    let mut k = K(a);
    let o = std::mem::take(&mut k);
    k.0
}
pub fn asked_for(a: u8, b: u8) -> u8 {
    fn g(n: u8) -> Result<u8, E2> {
        let x = e1(n)?;
        Ok(x)
    }
    match g(a) {
        Ok(n) => n,
        Err(E2::B(n)) => n,
    }
}
pub fn indexed(a: u8, b: u8) -> u8 {
    let l = L {
        v: vec![a, b],
        k: K(0),
    };
    l[0]
}
pub fn dereferenced(a: u8, b: u8) -> u8 {
    let l = L {
        v: vec![a, b],
        k: K(a),
    };
    l.0
}
pub fn against_a_byte(a: u8, b: u8) -> u8 {
    u8::from(K(a) == b)
}
pub fn read_back(a: u8, b: u8) -> u8 {
    "9".parse::<K>().unwrap().0
}
pub fn alike(a: u8, b: u8) -> u8 {
    u8::from(
        L {
            v: vec![a],
            k: K(a),
        } == L {
            v: vec![b],
            k: K(b),
        },
    )
}

#[derive(Clone, Copy)]
pub struct Pair<T> {
    x: T,
    y: T,
}

impl<T: Copy + Add<Output = T>> Add for Pair<T> {
    type Output = Pair<T>;

    fn add(self, o: Pair<T>) -> Pair<T> {
        Pair {
            x: self.x + o.x,
            y: self.y + o.x,
        }
    }
}

impl<T> Index<usize> for Pair<T> {
    type Output = T;

    fn index(&self, i: usize) -> &T {
        if i == 0 { &self.y } else { &self.x }
    }
}

#[derive(Clone, Copy)]
pub struct Meters(u32);

impl Mul<u32> for Meters {
    type Output = Meters;

    fn mul(self, o: u32) -> Meters {
        Meters(self.0 * o)
    }
}

impl Mul<Meters> for u32 {
    type Output = Meters;

    fn mul(self, o: Meters) -> Meters {
        Meters(self * o.0 + 1)
    }
}

impl Mul for Meters {
    type Output = Meters;

    fn mul(self, _: Meters) -> Meters {
        Meters(7)
    }
}

fn plus<T: Copy + Add<Output = T>>(a: T, b: T) -> T {
    a + b
}

pub fn generic_sums(a: u8, b: u8) -> u8 {
    let pair = Pair { x: a / 4, y: b / 4 };
    let sum = plus(pair, pair + pair);
    plus(sum[0], pair[1] / 8)
}

pub fn three_products(a: u8, b: u8) -> u8 {
    let m = Meters(u32::from(a));
    let held = (m * 3).0 + (3 * m).0 * 2 + (m * m).0 + u32::from(b) * 5;
    (held % 251) as u8
}
