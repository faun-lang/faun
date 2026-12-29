//! A native build must reject every syntax error, including in an unused body.

#[test]
fn check_token_edits_against_the_full_parser() {
    let compile = |text: &str| crate::verify::build("test.fn", text);
    for seed in [
        "a = 1 f : (Nat, Nat) -> Nat f(x, y) -> x + y main!(h) -> h.exit!(U8.wrap(f(a, 3)))",
        "f(x) if x < 2 then x f(y) -> y + 3\nmain!(h) -> h.exit!(U8.wrap(f(4)))",
        "f(x) -> List.range(x).size()\nmain!(h) -> h.exit!(U8.wrap(f(3)))",
        "apply(g, x) -> g(x)\nmain!(h) -> h.exit!(U8.wrap(apply(|y| y + 1, 3)))",
        "f(x) -> (y = x + 1 y * 2)\nmain!(h) -> h.exit!(U8.wrap(f(1)))",
        "main!(h) -> h.exit!(if [1].get(0) == Ok(1) then 1 else 0)",
        "main!(h) -> h.run_stdin!(|{stdin, *}| \"${stdin.size()}\")",
        "f([], _) -> [] f([x, *xs], g) -> [g(x), *f(xs, g)] main!(h) -> h.exit!(U8.wrap(f([1], |i| i).sum()))",
        "Row = {x: Nat} n = 1 f(x) -> {x} main!(h) -> h.exit!(U8.wrap(f(n).x))",
        "Row = {x: Nat, y: Nat} f({x, y: z}) -> x + z main!(h) -> h.exit!(U8.wrap(f({x: 1, y: 2})))",
        "Row = {x: Nat, y: Nat} g(a, b, h) -> h(a, b) f(x) -> g.{x, y: 1} main!(h) -> h.exit!(U8.wrap(f(2).x))",
        "f(x) -> ((x << 2) ^ (x & 1)) main!(h) -> h.exit!(U8.wrap(f(2)))",
        "A : [Leaf, Node(A, A)] n(Leaf) -> 1 n(Node(x, y)) -> n(x) + n(y) main!(h) -> h.exit!(U8.wrap(n(Node(Leaf, Leaf))))",
        "f(r) -> if r is Ok(v) & v > 1 then v else 0 main!(h) -> h.exit!(U8.wrap(f(5.checked_sub(3))))",
        "f(xs) -> xs is ([] then 0 [x, *] then x) main!(h) -> h.exit!(U8.wrap(f([1, 2])))",
        "R = {x: Nat, y: Nat} f({x: 1, y}) -> y f({x, *}) -> x main!(h) -> h.exit!(U8.wrap(f({x: 1, y: 2})))",
        "unused(x) -> if x then 2 else 3\nmain!(h) -> h.exit!(1)",
    ] {
        compile(seed).unwrap();
        for pair in faun_syntax::lex::lex(seed).unwrap().windows(2) {
            let start = crate::wide(pair[0].start);
            for end in [start, crate::wide(pair[1].start)] {
                for token in [
                    "", " ", ",", "(", ")", " -> ", " else ", " + ", "x ", " = ", " is ", "|",
                ] {
                    let text = format!("{}{token}{}", &seed[..start], &seed[end..]);
                    if faun_syntax::parse(&text).is_err() {
                        assert!(compile(&text).is_err(), "{text}");
                    }
                }
            }
        }
    }
}
