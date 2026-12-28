//! Check SSA with both caller and callee available in tests.

#![expect(
    clippy::too_many_lines,
    reason = "functions here predate the limits and are still to split"
)]

use super::{
    check::{
        BOOL, DATA, DOUBLES, EMPTY, END_LIST, END_RECORD, INT, NAT, RECORD, STATUS, U16, U32, U64,
        WORDS,
    },
    front, modules,
    ssa::{Bin, End, Inst, Repr, Val},
};
use std::{collections::HashMap, path::PathBuf};

fn verify(name: &str, text: &str) -> Result<(), String> {
    let package = modules::load(name, text)?;
    let files = package.index()?;
    let mut functions = HashMap::new();
    front::check(&files, &mut |id, f| {
        functions.insert(id, f.clone());
    })?;
    for (&id, f) in &functions {
        let ty = |v: Val| f.repr[v.index()].ty();
        let double = |v: Val| f.repr[v.index()] == Repr::DOUBLE;
        let literal = |v, n| {
            f.code
                .iter()
                .any(|&(x, op)| x == v && matches!(op, Inst::Num(k) if k == n))
        };
        assert!(!f.repr.contains(&Repr::PENDING), "{name} function {id}");
        for block in &f.blocks {
            let code = &f.code[block.range()];
            for (i, &(v, inst)) in code.iter().enumerate() {
                let ok = match inst {
                    Inst::Binary(op, a, b) => {
                        let (a, b) = (double(a), double(b));
                        match op {
                            Bin::Float => !a && !b && double(v),
                            _ if op.condition().is_some() => {
                                a == b && matches!(ty(v), BOOL | STATUS)
                            }
                            Bin::Xor => a == double(v) && !b, // includes changing the sign bit
                            _ if op.floating() => a && b && double(v),
                            _ => !a && !b && !double(v),
                        }
                    }
                    Inst::Read(list, at) => {
                        !double(at) && front::loops::item(ty(list)) == Some(ty(v))
                    }
                    Inst::Store(list, at, x) => {
                        let list = ty(list);
                        // Records have mixed fields. Slot -1 holds the list length.
                        !double(at)
                            && (matches!(list, RECORD..=END_RECORD)
                                || double(x) == (list == DOUBLES && !literal(at, -1)))
                    }
                    Inst::Call(target, args) => {
                        let g = &functions[&target.index()];
                        let args = f.args(args);
                        let agrees = |x: Val, y: Val| {
                            let returned = g.repr[y.index()].ty();
                            ty(x) == returned
                                // Numeric conversions can reuse the same SSA word.
                                || matches!((ty(x),returned),(INT | NAT | U16 | U32 | U64, INT | NAT | U16 | U32 | U64) | (WORDS..=END_LIST, EMPTY))
                        };
                        args.len() == g.arity()
                            && g.blocks[0]
                                .params()
                                .zip(args)
                                .all(|(p, &a)| double(a) == (g.repr[p.index()] == Repr::DOUBLE))
                            && match g.blocks.last().unwrap().end {
                                End::Return(results) => match *g.args(results) {
                                    [x] => agrees(v, x),
                                    [x, y] => {
                                        agrees(v, x)
                                            && matches!(code.get(i + 1), Some((w, Inst::Second)) if agrees(*w, y))
                                    }
                                    _ => false,
                                },
                                _ => false,
                            }
                    }
                    _ => true,
                };
                assert!(ok, "{name} function {id}, value {v:?}, {inst:?}, {f:?}");
            }
            let (to, args) = match block.end {
                End::Jump(to, args) => (to, args),
                End::Branch(cond, ..) => {
                    assert!(
                        matches!(ty(cond), BOOL | STATUS | DATA),
                        "{name} function {id}, {cond:?}: {f:?}"
                    );
                    continue;
                }
                End::Return(_) => continue,
            };
            let target = &f.blocks[to.index()];
            assert_eq!(
                args.len(),
                target.params.len(),
                "{name} function {id}, {f:?}"
            );
            for (p, &v) in target.params().zip(f.args(args)) {
                // The loop seed can use the all-zero bits of 0.0.
                assert!(
                    double(p) == double(v) || double(p) && ty(v) == INT && literal(v, 0),
                    "{name} function {id}, {v:?} -> {p:?}, {f:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn forward_results() {
    verify(
        "main.fn",
        r#"main!(h) -> h.run!(|{args}| (
  x = f(0)
  y = f(1)
  "${(x == y).select(1, 0)} ${(flag(0) == flag(1)).select(1, 0)}"
))
f(i) -> g(i)
g(i) -> if i == 0 then -0.0 else 0.0
flag(i) -> i == 0"#,
    )
    .unwrap();
}

#[test]
fn filtered_sum_joins_doubles() {
    verify(
        "main.fn",
        r#"main!(h) -> h.run!(|{args}| (
  x = List.range(6).keep_if(|i| i < 4).map(|i| F64.round_of_nat(i)).sum()
  "${x.to_fixed(1)}"
))"#,
    )
    .unwrap();
}

#[test]
fn undecided_types_fit_a_byte() {
    use std::fmt::Write;
    let (mut calls, mut functions) = (String::new(), String::new());
    for i in 0..300 {
        writeln!(calls, "  x{i} = f{i}([])").unwrap();
        writeln!(functions, "f{i}(xs) -> f{i}(xs)").unwrap();
    }
    let text = format!("main!(h) -> h.run!(|{{args}}| (\n{calls}  \"${{x0}}\"\n))\n{functions}");
    verify("main.fn", &text).unwrap();
}

#[test]
fn check_compilable_programs() {
    let mut dirs = vec![
        std::env::var_os("CASES")
            .map_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")), PathBuf::from),
    ];
    let mut checked = 0;
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if entry.file_type().unwrap().is_dir() {
                dirs.push(path);
            } else if path.extension().is_some_and(|e| e == "fn") {
                let text = std::fs::read_to_string(&path).unwrap();
                checked += usize::from(verify(path.to_str().unwrap(), &text).is_ok());
            }
        }
    }
    eprintln!("{checked} programs");
    assert!(checked > 0);
}
