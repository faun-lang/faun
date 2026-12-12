//! Time a source file through unoptimized Barb with the standard library
//! snapshot loaded as in the CLI. Backend work and dropping Barb are excluded.

use faun_frontend::{Platform, lower_to_barb, standard_snapshot, use_standard_snapshot};
use std::hint::black_box;
use std::path::Path;
use std::time::{Duration, Instant};

// Use the same allocator as the compiler.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const EXAMPLES: &[&str] = &[
    "hello.fn",
    "bench/codon-count.fn",
    "bench/grep.fn",
    "bench/hex-encode.fn",
    "bench/sat.fn",
    "bench/wordfreq.fn",
    "benchmarks-game/n-body/main.fn",
    "newton.fn",
];

fn main() {
    let filter = std::env::args()
        .skip(1)
        .find(|arg| !arg.starts_with('-'))
        .unwrap_or_default();
    let snapshot = standard_snapshot().expect("the built-in standard library checks");
    use_standard_snapshot(snapshot.leak());
    let platform = Platform::new("x86_64-linux");
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    println!("{:36} median through Barb", "example");
    for name in EXAMPLES.iter().filter(|name| name.contains(&filter)) {
        let elapsed = measure(&examples.join(name), &platform);
        println!("{name:36} {elapsed:>10.2?}");
    }
}

fn measure(source: &Path, platform: &Platform) -> Duration {
    let compile =
        || black_box(lower_to_barb(source, platform).unwrap_or_else(|error| panic!("{error}")));
    for _ in 0..2 {
        compile();
    }
    let mut times = [Duration::ZERO; 7];
    for time in &mut times {
        let start = Instant::now();
        let program = compile();
        *time = start.elapsed();
        drop(program);
    }
    times.sort_unstable();
    times[times.len() / 2]
}
