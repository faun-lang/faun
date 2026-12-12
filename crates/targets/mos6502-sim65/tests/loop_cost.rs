//! The cost of a tight loop on the 6502, in cycles per iteration.
//!
//! The cycles of one iteration count are subtracted from another's, so that
//! startup, the frame and exit cancel. Both counts are above 255, so the
//! loop bound is two bytes in each and the two bodies are the same code.
//! Counts on either side of 255 compile to different loops, and subtracting
//! them measures nothing. The ceiling is a ratchet, not a goal: lower it
//! when the target improves, and do not raise it without saying why. For
//! scale, `cc65 -O` compiles the same loop to 45 cycles an iteration.

use std::fs;
use std::process::Command;

use faun_machine::ir::Class::Word;
use faun_machine::ir::{Binary, Program, Relation};
use faun_machine::targets::Target;
use faun_mos6502_sim65::Mos6502Sim65;

/// The same loop as `for (i = 0; i < limit; i++) acc += i;` in C.
fn summing_loop(limit: u64) -> Program {
    let (mut program, main) = Program::new("main");
    program.define(main, |b, _| {
        let zero = b.constant(Word, 0);
        let start = b.constant(Word, 0);
        let total = b.loop_(&[start, zero], &[Word], |b, params| {
            let (i, acc) = (params[0], params[1]);
            let bound = b.constant(Word, limit);
            let going = b.compare(Relation::Less, i, bound);
            b.if_(
                going,
                &[Word],
                |b| {
                    let one = b.constant(Word, 1);
                    let next = b.binary(Binary::Add, i, one);
                    let sum = b.binary(Binary::Add, acc, i);
                    b.continue_(&[next, sum]);
                },
                |b| b.break_(&[acc]),
            );
        });
        b.ret(&[total[0]]);
    });
    program
}

fn run(program: &Program) -> (u64, i32) {
    // Tests run at once in one process, so a clock reading can repeat but a
    // counter cannot.
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    faun_machine::ir::validate(program).expect("a well-formed program");
    let at = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("faun-cost-{}-{at}", std::process::id()));
    fs::create_dir_all(&dir).expect("a scratch directory");
    let path = dir.join("image");
    fs::write(&path, Mos6502Sim65.emit(program)).expect("the image");

    let output = Command::new("sim65")
        .arg("-c")
        .arg(&path)
        .output()
        .expect("sim65 on the path");
    fs::remove_dir_all(&dir).ok();

    let status = output.status.code().expect("the image was not signalled");
    // The simulator prints its cycle count on stdout or stderr depending on
    // the build.
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let cycles = text
        .lines()
        .rev()
        .find_map(|line| line.trim().strip_suffix(" cycles")?.trim().parse().ok())
        .unwrap_or_else(|| panic!("no cycle count in {text:?}"));
    (cycles, status)
}

#[test]
fn loop_iteration_within_cycle_ceiling() {
    const CEILING: u64 = 36;
    let (low, high) = (300u64, 1300u64);

    let (cheap, small) = run(&summing_loop(low));
    let (dear, large) = run(&summing_loop(high));

    // An exit status carries only the low byte of each sum.
    assert_eq!(
        small,
        i32::from(44850u16.to_le_bytes()[0]),
        "the sum to {low}"
    );
    assert_eq!(
        large,
        i32::from(57918u16.to_le_bytes()[0]),
        "the sum to {high}"
    );

    let each = (dear - cheap) / (high - low);
    assert!(
        each <= CEILING,
        "an iteration costs {each} cycles; the ceiling is {CEILING}"
    );
}

/// Loops that count by value take tens of thousands of iterations on these
/// inputs, so bitwise legalization must stay bounded by sixteen word bits.
#[test]
fn arithmetic_cost_bounded_by_word_bits() {
    for (op, pair) in [
        (Binary::Mul, (1, 65535)),
        (Binary::Mul, (65535, 1)),
        (Binary::Div, (65535, 1)),
        (Binary::Mod, (65535, 1)),
        (Binary::Div, (65535, 32768)),
        (Binary::Mod, (65535, 0)),
    ] {
        let program = faun_machine::programs::arithmetic::cases(16, op, &[pair]);
        let (cycles, status) = run(&program);
        assert_eq!(status, 0, "{op:?} {pair:?}");
        assert!(cycles <= 1400, "{op:?} {pair:?}: {cycles} cycles");
    }
}
