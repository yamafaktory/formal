use std::sync::{
    Mutex,
    MutexGuard,
};

pub fn each(a: &Mutex<i64>, b: &Mutex<i64>) {
    *a.lock().unwrap() = 1;
    *b.lock().unwrap() += 2;
}

pub fn twice(a: &Mutex<i64>, b: &Mutex<i64>) {
    *a.lock().unwrap() += 1;
    *a.lock().unwrap() *= 3;
    *b.lock().unwrap() -= 1;
}

pub fn named_twice(a: &Mutex<i64>, b: &Mutex<i64>) {
    {
        let mut g = a.lock().unwrap();
        *g += 5;
    }
    {
        let mut g = b.lock().unwrap();
        *g += 7;
    }
    let (mut g, h) = (1, 2);
    g += h;
    *a.lock().unwrap() += g;
}

pub fn ignores_poison(a: &Mutex<i64>, b: &Mutex<i64>) {
    let mut g = a.lock().unwrap_or_else(|e| e.into_inner());
    let mut h = b.lock().unwrap();
    *h = 1;
    *g = 2;
}

pub fn early(a: &Mutex<i64>, b: &Mutex<i64>) {
    let mut g = a.lock().unwrap();
    *g += 1;
    if *g > 5 {
        return;
    }
    *b.lock().unwrap() = 0;
}

pub fn ended(a: &Mutex<i64>, b: &Mutex<i64>) {
    let mut g = a.lock().unwrap();
    *g = 4;
    drop(g);
    let h = b.lock().unwrap();
    *a.lock().unwrap() += *h;
}

pub fn swapped(a: &Mutex<i64>, b: &Mutex<i64>) {
    let mut g = a.lock().unwrap();
    let mut h = b.lock().unwrap();
    std::mem::swap(&mut *g, &mut *h);
}

pub fn guards_swapped(a: &Mutex<i64>, b: &Mutex<i64>) {
    let mut g = a.lock().unwrap();
    let mut h = b.lock().unwrap();
    std::mem::swap(&mut g, &mut h);
    *g = 5;
}

fn adds(n: &mut i64) {
    *n += 100;
}

pub fn lent(a: &Mutex<i64>, b: &Mutex<i64>) {
    let mut g = a.lock().unwrap();
    adds(&mut g);
    *b.lock().unwrap() = *g;
}

fn eats(mut g: MutexGuard<'_, i64>) {
    *g = 9;
}

pub fn moved(a: &Mutex<i64>, b: &Mutex<i64>) {
    let mut g = a.lock().unwrap();
    *g = 3;
    eats(g);
    *b.lock().unwrap() = 6;
}
