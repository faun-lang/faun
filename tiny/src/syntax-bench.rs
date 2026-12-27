// Measures the full Faun grammar separately from the tiny compiler.
#[path = "core/parallel.rs"]
mod parallel;
use std::{hint::black_box, time::Instant};

fn main() {
    let mut args = std::env::args().skip(1);
    let rounds: usize = args.next().unwrap().parse().unwrap();
    let jobs = args.next().unwrap().parse().unwrap();
    let files: Vec<_> = args
        .map(|path| std::fs::read_to_string(path).unwrap())
        .collect();
    let bytes: usize = files.iter().map(String::len).sum();
    for mode in ["lex", "parse"] {
        for i in 0..=rounds {
            let start = Instant::now();
            let counts = parallel::map(&files, jobs, |s| {
                if mode == "lex" {
                    black_box(faun_syntax::lex::lex(s).unwrap()).len()
                } else {
                    black_box(faun_syntax::parse(s).unwrap()).items.len()
                }
            });
            let ns = start.elapsed().as_nanos();
            if i != 0 {
                println!(
                    "{mode},{jobs},{i},{bytes},{ns},{}",
                    counts.iter().sum::<usize>()
                );
            }
        }
    }
}
