//! 4,000 naps of 1 ms, 16 at a time for each thread, five times over.
use std::sync::Arc;
use std::sync::atomic::{AtomicI64, Ordering};
use std::time::{Duration, Instant};

#[tokio::main]
async fn main() {
    let hands = 16 * std::thread::available_parallelism().unwrap().get();
    for _ in 0..5 {
        let start = Instant::now();
        let next = Arc::new(AtomicI64::new(0));
        let all: Vec<_> = (0..hands)
            .map(|_| {
                let next = next.clone();
                tokio::spawn(async move {
                    while next.fetch_add(1, Ordering::Relaxed) < 4000 {
                        tokio::time::sleep(Duration::from_millis(1)).await;
                    }
                })
            })
            .collect();
        for one in all {
            one.await.unwrap();
        }
        println!("{}", start.elapsed().as_micros());
    }
}
