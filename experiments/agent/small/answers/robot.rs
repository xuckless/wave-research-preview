use std::collections::HashSet;

fn main() {
    let arg = std::env::args().nth(1).unwrap();
    let steps = [(0, 1), (1, 0), (0, -1), (-1, 0)];
    let (mut x, mut y, mut facing) = (0i64, 0i64, 0usize);
    let mut seen = HashSet::new();
    seen.insert((0, 0));
    for c in arg.chars() {
        let (dx, dy) = steps[facing];
        match c {
            'F' => {
                x += dx;
                y += dy;
            }
            'B' => {
                x -= dx;
                y -= dy;
            }
            'R' => facing = (facing + 1) % 4,
            'L' => facing = (facing + 3) % 4,
            _ => {
                eprintln!("unknown command");
                std::process::exit(2);
            }
        }
        seen.insert((x, y));
    }
    println!("{} {} {} {}", x, y, ['N', 'E', 'S', 'W'][facing], seen.len());
}
