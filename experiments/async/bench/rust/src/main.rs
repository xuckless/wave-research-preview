//! The Rust rival, on Tokio. `server echo|http one|all` listens on a free loopback port and prints it: one task per
//! connection, hyper for HTTP. `server spawn|channel|wait|crowd one` times tasks without io and prints seconds and a check sum.

use std::convert::Infallible;
use std::future::Future;
use std::sync::Arc;
use std::time::Instant;

use http_body_util::Full;
use hyper::body::Bytes;
use hyper::header::{HeaderValue, CONTENT_TYPE};
use hyper::service::service_fn;
use hyper::{server::conn::http1, Response};
use hyper_util::rt::TokioIo;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::runtime::Builder;
use tokio::sync::Notify;

const BUFFER: usize = 16384; // the same in all three servers
const TASKS: u64 = 1_000_000;
const BATCH: u64 = 10_000;
const CAPACITY: usize = 128;

async fn serve<F: Future<Output = ()> + Send + 'static>(session: fn(TcpStream) -> F) {
    let listener = TcpListener::bind("127.0.0.1:0").await.expect("bind");
    println!("{}", listener.local_addr().expect("address").port());
    loop {
        if let Ok((stream, _)) = listener.accept().await {
            let _ = stream.set_nodelay(true);
            tokio::spawn(session(stream));
        }
    }
}

async fn echo(mut stream: TcpStream) {
    let mut buffer = vec![0; BUFFER];
    loop {
        match stream.read(&mut buffer).await {
            Ok(0) | Err(_) => return,
            Ok(n) => {
                if stream.write_all(&buffer[..n]).await.is_err() {
                    return;
                }
            }
        }
    }
}

async fn http(stream: TcpStream) {
    let hello = service_fn(|_| async {
        let mut reply = Response::new(Full::new(Bytes::from_static(b"Hello, World!")));
        reply.headers_mut().insert(CONTENT_TYPE, HeaderValue::from_static("text/plain"));
        Ok::<_, Infallible>(reply)
    });
    let _ = http1::Builder::new().serve_connection(TokioIo::new(stream), hello).await;
}

async fn timed(work: impl Future<Output = u64>) {
    let start = Instant::now();
    let sum = work.await;
    println!("{} {sum}", start.elapsed().as_secs_f64());
}

async fn spawn() -> u64 {
    let mut sum = 0;
    let mut handles = Vec::with_capacity(BATCH as usize);
    for first in (0..TASKS).step_by(BATCH as usize) {
        handles.extend((first..first + BATCH).map(|i| tokio::spawn(async move { i })));
        for handle in handles.drain(..) {
            sum += handle.await.expect("task");
        }
    }
    sum
}

async fn channel() -> u64 {
    let (tx, mut rx) = tokio::sync::mpsc::channel(CAPACITY);
    tokio::spawn(async move {
        for i in 0..TASKS {
            tx.send(i).await.expect("receiver");
        }
    });
    let receiver = tokio::spawn(async move {
        let mut sum = 0;
        while let Some(message) = rx.recv().await {
            sum += message;
        }
        sum
    });
    receiver.await.expect("task")
}

/// Each waits once: every one is woken by the one before it, and then wakes the next.
async fn wait(rounds: u64, at_a_time: u64) -> u64 {
    let signal = Arc::new(Notify::new());
    let mut sum = 0;
    let mut handles = Vec::with_capacity(at_a_time as usize + 1);
    for _ in 0..rounds {
        for _ in 0..at_a_time {
            let signal = signal.clone();
            handles.push(tokio::spawn(async move {
                signal.notified().await;
                signal.notify_one();
            }));
        }
        let first = signal.clone();
        handles.push(tokio::spawn(async move { first.notify_one() }));
        for handle in handles.drain(..) {
            handle.await.expect("task");
        }
        // The last one woke nobody.
        signal.notified().await;
        sum += at_a_time;
    }
    sum
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [mode, cores] = &args[..] else { usage() };
    let mut runtime = match cores.as_str() {
        "one" => Builder::new_current_thread(),
        "all" => Builder::new_multi_thread(),
        _ => usage(),
    };
    // With it Tokio asks the system for news after every 61 tasks, also where nothing uses a socket.
    if matches!(mode.as_str(), "echo" | "http") {
        runtime.enable_io();
    }
    let runtime = runtime.build().expect("runtime");
    match mode.as_str() {
        "echo" => runtime.block_on(serve(echo)),
        "http" => runtime.block_on(serve(http)),
        "spawn" => runtime.block_on(timed(spawn())),
        "channel" => runtime.block_on(timed(channel())),
        "wait" => runtime.block_on(timed(wait(250, 400))),
        "crowd" => runtime.block_on(timed(wait(1, 100_000))),
        _ => usage(),
    }
}

fn usage() -> ! {
    eprintln!("usage: server echo|http|spawn|channel|wait|crowd one|all");
    std::process::exit(2)
}
