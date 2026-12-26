pub(crate) const EXIT_ZERO: &str = "main!(host) -> host.exit!(0)";

/// A program reading the count of its arguments as `count`, then `body`.
macro_rules! counted {
    ($body:literal) => {
        concat!(
            "main!(host) -> (\n  args = host.args!()\n  count = args.size()\n",
            $body,
            "\n)\n"
        )
    };
}

pub(super) const GREETING: &str = include_str!("../../../../examples/minimal-hello.fn");

pub(super) const LADDER: [(&str, &str); 9] = [
    ("a constant", EXIT_ZERO),
    ("the count", counted!("  host.exit!(U8.wrap(count))")),
    (
        "the count and a constant",
        counted!("  host.exit!(U8.wrap(count + 4))"),
    ),
    (
        "the low bits of a sum",
        counted!("  host.exit!(U8.wrap(count + count))"),
    ),
    (
        "the count under a guard",
        counted!(
            "  kept = if count < 4 then count else host.exit!(0)\n  host.exit!(U8.wrap(kept))"
        ),
    ),
    (
        "the count and more",
        counted!(
            "  kept = if count < 4 then count else host.exit!(0)\n  host.exit!(U8.wrap(kept + 4))"
        ),
    ),
    // `a` feeds both `b` and the final addition: a target with one
    // accumulator has to choose which side to load first, and need not
    // store the side it already holds. `b` is `a` with the count's bits
    // turned over rather than the count added, so that no rearranging of
    // sums makes the three one product: what is asked is where two values
    // wanted twice are kept, and that stays the question.
    (
        "a shared intermediate",
        counted!(
            "  kept = if count < 32 then count else host.exit!(0)\n  a = kept + 3\n  b = a.xor(kept)\n  host.exit!(U8.wrap(a + b))"
        ),
    ),
    // The first loop: a count going down to zero and a total going up
    // by it. By hand it is the total in the accumulator, the count where
    // it is stepped, and three instructions a turn.
    (
        "a count down",
        "total : (Nat, Nat) -> Nat
         total(0, sum) -> sum
         total(left, sum) -> total(left - 1, sum + left)

         main!(host) -> (
           args = host.args!()
           count = args.size()
           kept = if count < 12 then count else host.exit!(0)
           host.exit!(U8.wrap(total(kept, 0)))
         )",
    ),
    ("a greeting", GREETING),
];
