//! examples/cores.wave with tokio: a line comes, a hash of it goes back.
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

fn hash(line: &[u8]) -> i64 {
    let mut h = 7i64;
    for _ in 0..2000 {
        for b in line {
            h = h.wrapping_mul(31) ^ i64::from(*b);
        }
    }
    h
}

async fn session(mut c: TcpStream) -> std::io::Result<()> {
    let mut line = Vec::new();
    let mut got = [0; 4096];
    loop {
        let n = c.read(&mut got).await?;
        if n == 0 {
            return Ok(());
        }
        for b in &got[..n] {
            if *b != b'\n' {
                line.push(*b);
                continue;
            }
            c.write_all(format!("{}\n", hash(&line)).as_bytes()).await?;
            line.clear();
        }
    }
}

#[tokio::main]
async fn main() -> std::io::Result<()> {
    let l = TcpListener::bind("127.0.0.1:0").await?;
    println!("port {}", l.local_addr()?.port());
    loop {
        let (c, _) = l.accept().await?;
        tokio::spawn(session(c));
    }
}
