use std::{
    sync::{
        Arc,
        Mutex,
        atomic::{
            AtomicBool,
            AtomicU8,
            AtomicU32,
            AtomicUsize,
            Ordering,
        },
        mpsc,
    },
    thread,
};

const MSG: &str = "no task panics";

pub fn lost_update() -> u32 {
    let c = Arc::new(Mutex::new(0u32));
    let d = Arc::clone(&c);
    let h = thread::spawn(move || {
        let v = *d.lock().unwrap();
        *d.lock().unwrap() = v + 1;
    });
    let v = *c.lock().unwrap();
    *c.lock().unwrap() = v + 1;
    h.join().unwrap();
    let r = *c.lock().unwrap();
    r
}

pub fn one_step_each() -> u32 {
    let counter = Arc::new(Mutex::new(0));
    let mut handles = vec![];
    for _ in 0..3 {
        let counter = Arc::clone(&counter);
        let handle = thread::spawn(move || {
            let mut num = counter.lock().unwrap();
            *num += 1;
        });
        handles.push(handle);
    }
    for handle in handles {
        handle.join().unwrap();
    }
    let r = *counter.lock().unwrap();
    r
}

pub fn two_locks_in_two_orders() -> u32 {
    let a = Arc::new(Mutex::new(1u32));
    let b = Arc::new(Mutex::new(2u32));
    let c = a.clone();
    let d = b.clone();
    let h = thread::spawn(move || {
        let x = d.lock().unwrap();
        let mut y = c.lock().unwrap();
        *y += *x;
    });
    {
        let x = a.lock().unwrap();
        let mut y = b.lock().unwrap();
        *y += *x;
    }
    h.join().unwrap();
    let r = *a.lock().unwrap();
    r
}

pub fn one_relaxed_counter() -> usize {
    let n = AtomicUsize::new(0);
    thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                for _ in 0..2 {
                    n.fetch_add(1, Ordering::Relaxed);
                }
            });
        }
    });
    n.load(Ordering::Relaxed)
}

pub fn a_load_and_a_store() -> u32 {
    let n = Arc::new(AtomicU32::new(0));
    let m = n.clone();
    let h = thread::spawn(move || {
        let v = m.load(Ordering::SeqCst);
        m.store(v + 1, Ordering::SeqCst);
    });
    let v = n.load(Ordering::SeqCst);
    n.store(v + 5, Ordering::SeqCst);
    h.join().unwrap();
    n.load(Ordering::SeqCst)
}

pub fn two_senders() -> u32 {
    let (tx, rx) = mpsc::channel();
    let mut handles = Vec::new();
    for i in 1..3 {
        let tx = tx.clone();
        handles.push(thread::spawn(move || {
            tx.send(i * 10u32).unwrap();
            tx.send(i).unwrap();
        }));
    }
    drop(tx);
    let mut first = 0u32;
    let mut sum = 0u32;
    for x in rx {
        if first == 0 {
            first = x;
        }
        sum += x;
    }
    for h in handles {
        h.join().unwrap();
    }
    sum * 100 + first
}

pub fn a_sender_that_stays() -> u32 {
    let (tx, rx) = mpsc::channel::<u32>();
    let t = tx.clone();
    let h = thread::spawn(move || {
        t.send(3).unwrap();
    });
    let mut sum = 0u32;
    while let Ok(x) = rx.recv() {
        sum += x;
    }
    h.join().unwrap();
    drop(tx);
    sum
}

pub fn a_value_from_each(n: u32) -> u32 {
    let hs: Vec<_> = (0..3).map(|i| thread::spawn(move || n * i)).collect();
    let mut t = 0u32;
    for h in hs {
        t += h.join().unwrap();
    }
    t
}

pub fn a_test_before_the_lock() -> u32 {
    let m = Arc::new(Mutex::new(10u32));
    let k = m.clone();
    let h = thread::spawn(move || {
        if *k.lock().unwrap() >= 7 {
            *k.lock().unwrap() -= 7;
        }
    });
    if *m.lock().unwrap() >= 7 {
        *m.lock().unwrap() -= 7;
    }
    h.join().unwrap();
    let left = *m.lock().unwrap();
    left
}

pub fn a_guard_in_a_loop() -> u32 {
    let m = Arc::new(Mutex::new(0u32));
    let k = m.clone();
    let h = thread::spawn(move || {
        for i in 0..3u32 {
            let mut g = k.lock().unwrap();
            if *g > 2 {
                break;
            }
            *g += i;
        }
    });
    for _ in 0..2 {
        let mut g = m.lock().unwrap();
        *g = *g * 2 + 1;
        drop(g);
    }
    h.join().unwrap();
    let r = *m.lock().unwrap();
    r
}

pub fn compare_and_exchange() -> u32 {
    let n = Arc::new(AtomicU32::new(0));
    let k = n.clone();
    let h = thread::spawn(move || {
        loop {
            let v = k.load(Ordering::SeqCst);
            if k.compare_exchange(v, v + 3, Ordering::SeqCst, Ordering::SeqCst)
                .is_ok()
            {
                break;
            }
        }
    });
    n.store(10, Ordering::SeqCst);
    h.join().unwrap();
    n.load(Ordering::SeqCst)
}

pub fn a_flag_before_its_data() -> u32 {
    let ready = Arc::new(AtomicBool::new(false));
    let data = Arc::new(AtomicU32::new(0));
    let ready2 = ready.clone();
    let data2 = data.clone();
    let h = thread::spawn(move || {
        ready2.store(true, Ordering::SeqCst);
        data2.store(7, Ordering::SeqCst);
    });
    let v = if ready.load(Ordering::SeqCst) {
        data.load(Ordering::SeqCst)
    } else {
        1
    };
    h.join().unwrap();
    v
}

pub fn a_guard_during_a_join() -> u32 {
    let m = Arc::new(Mutex::new(0u32));
    let k = m.clone();
    let h = thread::spawn(move || {
        *k.lock().unwrap() += 1;
    });
    let g = m.lock().unwrap();
    h.join().unwrap();
    *g
}

pub fn a_value_from_a_scope() -> u32 {
    let m = Mutex::new(3u32);
    let s = thread::scope(|s| {
        let h = s.spawn(|| {
            let mut g = m.lock().unwrap();
            *g += 1;
            *g
        });
        s.spawn(|| {
            *m.lock().unwrap() *= 2;
        });
        h.join().unwrap()
    });
    let r = *m.lock().unwrap();
    s * 100 + r
}

pub fn a_receiver_that_is_gone() -> u32 {
    let (tx, rx) = mpsc::channel::<u32>();
    let h = thread::spawn(move || {
        let v = rx.recv().unwrap();
        v
    });
    tx.send(1).unwrap();
    tx.send(2).unwrap();
    let r = h.join().unwrap();
    r
}

pub fn joined_at_once() -> u32 {
    let m = Arc::new(Mutex::new(0u32));
    let k = m.clone();
    thread::spawn(move || {
        *k.lock().unwrap() += 1;
    })
    .join()
    .unwrap();
    let r = *m.lock().unwrap();
    r
}

pub fn a_loop_that_leaves_a_receiver() -> u32 {
    let (tx, rx) = mpsc::channel::<u32>();
    let h = thread::spawn(move || {
        tx.send(1).unwrap();
        tx.send(2).unwrap();
    });
    let mut s = 0u32;
    for x in rx {
        s += x;
        if x == 1 {
            break;
        }
    }
    h.join().unwrap();
    s
}

pub fn a_receiver_that_a_loop_uses_up() -> u32 {
    let (tx, rx) = mpsc::channel::<u32>();
    thread::scope(|s| {
        s.spawn(|| {
            for x in rx {
                if x == 1 {
                    break;
                }
            }
        });
        tx.send(1).unwrap();
        tx.send(2).unwrap();
    });
    7
}

pub fn a_free_thread_in_a_scope() -> u32 {
    let m = Arc::new(Mutex::new(0u32));
    let k = m.clone();
    thread::scope(|s| {
        thread::spawn(move || {
            *k.lock().unwrap() += 1;
        });
        s.spawn(|| {
            *m.lock().unwrap() += 10;
        });
    });
    let r = *m.lock().unwrap();
    r
}

pub fn a_lock_with_a_told_type() -> u32 {
    let m: Arc<Mutex<u8>> = Arc::new(Mutex::new(200));
    let k = m.clone();
    let h = thread::spawn(move || {
        *k.lock().unwrap() += 100;
    });
    h.join().unwrap();
    let r = *m.lock().unwrap();
    r as u32
}

pub fn a_channel_with_a_told_type() -> u32 {
    let (tx, rx): (mpsc::Sender<u8>, mpsc::Receiver<u8>) = mpsc::channel();
    let h = thread::spawn(move || {
        tx.send(200).unwrap();
        tx.send(100).unwrap();
    });
    let a = rx.recv().unwrap();
    let b = rx.recv().unwrap();
    h.join().unwrap();
    let c = a + b;
    c as u32
}

pub fn a_shift_by_another_type() -> u32 {
    let x = 3u8;
    let h = thread::spawn(move || {
        let y = 1 << x;
        let z = y * 100;
        z as u32
    });
    let r = h.join().unwrap();
    r
}

pub fn a_lock_on_three_lines() -> u32 {
    let m = Arc::new(Mutex::new(0u32));
    let k = m.clone();
    let h = thread::spawn(move || {
        let mut g = k.lock().unwrap();
        *g += 1;
    });
    h.join().unwrap();
    let r = *m.lock().unwrap();
    r
}

pub fn a_lock_with_a_named_message() -> u32 {
    let m = Arc::new(Mutex::new(0u32));
    let k = m.clone();
    let h = thread::spawn(move || {
        let mut g = k.lock().expect(MSG);
        *g += 1;
    });
    h.join().unwrap();
    let r = *m.lock().unwrap();
    r
}

pub fn a_lock_made_from_a_lock() -> u32 {
    let a = Arc::new(Mutex::new(0u32));
    let k = a.clone();
    let h = thread::spawn(move || {
        let mut g = k.lock().unwrap();
        *g += 1;
        let n = AtomicU32::new(0);
        n.fetch_add(1, Ordering::SeqCst);
        *g += 1;
    });
    let b = Mutex::new(*a.lock().unwrap());
    h.join().unwrap();
    let r = *b.lock().unwrap();
    r
}

pub fn a_lock_made_from_a_message() -> u32 {
    let (tx, rx) = mpsc::channel::<u32>();
    let h = thread::spawn(move || {
        tx.send(4).unwrap();
    });
    let b = Mutex::new(rx.recv().unwrap());
    h.join().unwrap();
    let r = *b.lock().unwrap();
    r
}

pub fn a_lock_made_from_a_join() -> u32 {
    let h = thread::spawn(move || 4u32);
    let b = Mutex::new(h.join().unwrap());
    let r = *b.lock().unwrap();
    r
}

pub fn a_panic_before_a_wait(n: u32) -> u32 {
    let m = Arc::new(Mutex::new(1u32));
    let g = m.lock().unwrap();
    let k = m.clone();
    let h = thread::spawn(move || {
        let x = (1 - n) + *k.lock().unwrap();
        x
    });
    let r = h.join().unwrap();
    drop(g);
    r
}

pub fn a_name_in_the_end_of_a_range(n: u32) -> u32 {
    let n = n * 2;
    let m = Arc::new(Mutex::new(0u32));
    let k = m.clone();
    let h = thread::spawn(move || {
        *k.lock().unwrap() += 0;
    });
    for _ in 0..n {
        *m.lock().unwrap() += 1;
    }
    h.join().unwrap();
    let r = *m.lock().unwrap();
    r
}

pub fn a_channel_made_again() -> u32 {
    let m = Arc::new(Mutex::new(0u32));
    let k = m.clone();
    let h = thread::spawn(move || {
        *k.lock().unwrap() += 1;
    });
    let mut last = 0u32;
    for i in 0..2u32 {
        let (tx, rx) = mpsc::channel::<u32>();
        tx.send(i).unwrap();
        tx.send(i + 10).unwrap();
        last = rx.recv().unwrap();
        *m.lock().unwrap() += 1;
    }
    h.join().unwrap();
    last
}

pub fn an_exchange_that_the_code_unwraps() -> u32 {
    let n = Arc::new(AtomicU32::new(0));
    let k = n.clone();
    let h = thread::spawn(move || {
        k.compare_exchange(0, 1, Ordering::SeqCst, Ordering::SeqCst)
            .unwrap();
    });
    n.compare_exchange(0, 2, Ordering::SeqCst, Ordering::SeqCst)
        .unwrap();
    h.join().unwrap();
    n.load(Ordering::SeqCst)
}

pub fn a_message_without_a_value() -> u32 {
    let (tx, rx) = mpsc::channel::<Option<u32>>();
    let h = thread::spawn(move || {
        tx.send(None).unwrap();
    });
    rx.recv().unwrap().unwrap();
    h.join().unwrap();
    1
}

pub fn a_join_without_a_value() -> u32 {
    let h = thread::spawn(move || {
        let x: Option<u32> = None;
        x
    });
    h.join().unwrap().unwrap();
    1
}

pub fn an_atomic_with_a_computed_argument(n: u32) -> u32 {
    let a = Arc::new(AtomicU32::new(4));
    let k = a.clone();
    let h = thread::spawn(move || {
        k.fetch_and(n | 1, Ordering::SeqCst);
    });
    h.join().unwrap();
    a.load(Ordering::SeqCst)
}

pub fn an_exchange_whose_new_value_panics(n: u32) -> u32 {
    let a = Arc::new(AtomicU32::new(0));
    let k = a.clone();
    let h = thread::spawn(move || {
        k.store(5, Ordering::SeqCst);
    });
    let ok: bool = a
        .compare_exchange(5, n - 3, Ordering::SeqCst, Ordering::SeqCst)
        .is_ok();
    h.join().unwrap();
    if ok { 1 } else { 0 }
}

pub fn a_loop_that_counts_below_zero() -> u32 {
    let (tx, rx) = mpsc::channel::<u32>();
    let mut hs = Vec::new();
    for i in 0..2 {
        let tx = tx.clone();
        hs.push(thread::spawn(move || {
            if i - 1 < 5 {
                tx.send(i).unwrap();
            }
        }));
    }
    drop(tx);
    let mut s = 0u32;
    for x in rx {
        s += x;
    }
    for h in hs {
        h.join().unwrap();
    }
    s
}

pub fn a_map_that_counts_too_far() -> u32 {
    let a = Arc::new(AtomicU8::new(0));
    let hs: Vec<_> = (0..2)
        .map(|i| {
            let a = a.clone();
            thread::spawn(move || {
                if i + 255 > 3 {
                    a.fetch_add(i, Ordering::SeqCst);
                }
            })
        })
        .collect();
    for h in hs {
        h.join().unwrap();
    }
    a.load(Ordering::SeqCst) as u32
}

pub fn a_scope_in_a_scope() -> u32 {
    let n = AtomicU32::new(0);
    let mut r = 0u32;
    thread::scope(|a| {
        thread::scope(|b| {
            a.spawn(|| {
                n.fetch_add(1, Ordering::SeqCst);
            });
            b.spawn(|| {
                n.fetch_add(10, Ordering::SeqCst);
            });
        });
        r = n.load(Ordering::SeqCst);
    });
    r
}

pub fn a_task_that_drops_in_the_order_of_use() -> u32 {
    let (a_tx, a_rx) = mpsc::channel::<u32>();
    let (b_tx, b_rx) = mpsc::channel::<u32>();
    thread::spawn(move || {
        a_tx.send(1).unwrap();
        let v = b_rx.recv().unwrap();
        assert!(v == 1);
    });
    b_tx.send(1).unwrap();
    let mut s = 0u32;
    for x in a_rx {
        s += x;
    }
    b_tx.send(1).unwrap();
    s
}
