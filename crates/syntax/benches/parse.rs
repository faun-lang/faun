use std::hint::black_box;
use std::time::{Duration, Instant};

/// The compiler uses this allocator, so the timings match a real compile.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

const LINES: usize = 100_000;
const GOAL: f64 = 500_000.0;
const RUNS: usize = 7;

fn main() {
    let clauses = "id(x) -> x\n".repeat(LINES);
    let mixed_block = concat!(
        "Tree(a) : [Leaf(a), Branch(Tree(a), Tree(a))]\n",
        "size : Tree(Nat) -> Nat\n",
        "size(Leaf(_)) -> 1\n",
        "size(Branch(left, right)) -> size(left) + size(right) + 1\n",
        "compute(value) -> (\n  next = value.step(1)\n  next * 2 + 3\n)\n",
    );
    let mixed = mixed_block.repeat(LINES / 5);
    let constructors = "build(x) -> Succ(Succ(Succ(Succ(Succ(Succ(x))))))\n".repeat(LINES);

    benchmark("clauses", &clauses, LINES);
    benchmark("mixed", &mixed, LINES);
    benchmark("ctors", &constructors, LINES);
    // The time zone database is a module of records and lists, like a large
    // generated source.
    let tzdb = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../frontend/examples/libraries/datetime/src/tzdb.fn"
    ))
    .expect("the bundled time zone database is readable from the crate");
    let items = faun_syntax::parse(&tzdb)
        .expect("the bundled time zone database parses")
        .items
        .len();
    benchmark("tzdb", &tzdb, items);
}

fn benchmark(name: &str, source: &str, items: usize) {
    let tokens = faun_syntax::lex::lex(black_box(source)).expect("benchmark source lexes");
    black_box(tokens);
    let module = faun_syntax::parse(black_box(source)).expect("benchmark source parses");
    assert_eq!(module.items.len(), items);
    black_box(module);

    let lex = best_of(|| {
        let tokens = faun_syntax::lex::lex(black_box(source)).expect("benchmark source lexes");
        black_box(tokens);
    });
    let parse = best_of(|| {
        let module = faun_syntax::parse(black_box(source)).expect("benchmark source parses");
        black_box(module);
    });

    let size = SourceSize {
        bytes: source.len(),
        lines: source.lines().count(),
    };
    print_rate(name, "lex", size, lex);
    print_rate(name, "lex + parse", size, parse);
}

fn best_of(mut run: impl FnMut()) -> Duration {
    let mut best = Duration::MAX;
    for _ in 0..RUNS {
        let started = Instant::now();
        run();
        best = best.min(started.elapsed());
    }
    best
}

#[derive(Clone, Copy)]
struct SourceSize {
    bytes: usize,
    lines: usize,
}

fn print_rate(name: &str, stage: &str, SourceSize { bytes, lines }: SourceSize, elapsed: Duration) {
    let lines_per_second = count_to_f64(lines) / elapsed.as_secs_f64();
    let mib_per_second = count_to_f64(bytes) / elapsed.as_secs_f64() / (1024.0 * 1024.0);
    println!(
        "{name:7} {stage:11}: {lines_per_second:>9.0} lines/s, \
         {mib_per_second:>6.1} MiB/s ({:.3}s; goal {GOAL:.0} lines/s)",
        elapsed.as_secs_f64()
    );
}

fn count_to_f64(count: usize) -> f64 {
    f64::from(u32::try_from(count).expect("benchmark input is smaller than 4 GiB"))
}
