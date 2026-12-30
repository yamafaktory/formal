use std::sync::Arc;

use tokio::sync::{
    Mutex,
    mpsc,
};

pub async fn three_senders() -> u32 {
    let (tx, mut rx) = mpsc::channel::<u32>(2);
    for i in 0..3 {
        let tx = tx.clone();
        tokio::spawn(async move {
            tx.send(i).await.unwrap();
        });
    }
    drop(tx);
    let mut total = 0u32;
    while let Some(v) = rx.recv().await {
        total += v;
    }
    total
}

pub async fn lost_update() -> u32 {
    let m = Arc::new(Mutex::new(0u32));
    let k = Arc::clone(&m);
    let h = tokio::spawn(async move {
        let v = *k.lock().await;
        tokio::task::yield_now().await;
        *k.lock().await = v + 1;
    });
    {
        let mut g = m.lock().await;
        *g += 1;
    }
    h.await.unwrap();
    let r = *m.lock().await;
    r
}
