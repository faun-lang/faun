//! Check finished SSA in tests, where every caller and callee is available.

use super::{
    check::{
        BOOL, BYTES, DATA, EMPTY, END_RECORD, F64, FLAGS, FOUND, INT, INTS, LAST, LONGS, NAT, NATS,
        NUM, NUMS, RANGE, RECORD, ROWS, SMALL, STATUS, STRIDE, TEXT, TEXTS, TRY_BYTES, TRY_INTS,
        TRY_NAT, TRY_RECORD, Ty, U8, U16, U32, U64, inner, payload,
    },
    front::{self, loops::item},
    modules,
    ssa::{Args, Bin, Block, BlockId, End, Host, Inst, Repr, Ssa, Val},
};
use std::{
    collections::{BTreeMap, HashSet},
    path::PathBuf,
};

type Check<T = ()> = Result<T, String>;

struct Program {
    functions: BTreeMap<usize, Ssa>,
    /// The functions that compute constants, in the order of their slots.
    constants: Vec<usize>,
}

fn build(name: &str, text: &str) -> Check<Program> {
    let package = modules::load(name, text)?;
    let mut program = Program {
        functions: BTreeMap::new(),
        constants: vec![],
    };
    front::check(&package.index()?, &mut |id, f| {
        if f.constant {
            program.constants.push(id);
        }
        program.functions.insert(id, f.clone());
    })?;
    Ok(program)
}

/// Return whether the program compiles. Panic if its SSA is wrong.
fn verify(name: &str, text: &str) -> bool {
    let Ok(program) = build(name, text) else {
        return false;
    };
    for (id, f) in &program.functions {
        if let Err(error) = program.function(f) {
            panic!("{name} function {id}: {error}\n{f:#?}");
        }
    }
    true
}

fn ensure(ok: bool, error: impl FnOnce() -> String) -> Check {
    if ok { Ok(()) } else { Err(error()) }
}

/// Whether a value of one type can be used as another. A number of any size
/// has its own layout. A word fits it, because lengths and indices are words
/// that can't be large. An empty list has no item type. `ROWS` is a list of
/// such lists.
fn fits(actual: Ty, expected: Ty) -> bool {
    if let (Some((a, m)), Some((b, n))) = (layers(actual), layers(expected)) {
        return m == n && (a == b || a == NUMS || b == NUMS);
    }
    let layout = |t| match t {
        INT | NAT | RANGE | TRY_NAT => NAT,
        BOOL | U64 | U32 | U16 | U8 | FOUND | STATUS => U64,
        TRY_RECORD..=LAST => payload(t).unwrap(),
        t => t,
    };
    let (a, b) = (layout(actual), layout(expected));
    a == b
        || actual == Repr::NEVER.ty()
        || expected == ANY
        || a == U64 && b == NAT
        || a == NUM && matches!(b, NAT | U64 | INDEX)
        || matches!(a, NAT | U64) && matches!(b, NUM | INDEX)
        || a == EMPTY && list(b)
        || b == EMPTY && list(a)
        || a == ROWS && item(b).is_some_and(list)
        || b == ROWS && item(a).is_some_and(list)
}

/// The layout of the innermost lists, and how many lists hold them. A string
/// is a list of its bytes.
fn layers(t: Ty) -> Option<(Ty, Ty)> {
    let t = match t {
        TEXT => BYTES,
        TEXTS => BYTES + STRIDE,
        TRY_INTS..=TRY_BYTES => payload(t)?,
        t => t,
    };
    let (t, n) = inner(t)?;
    let t = match t {
        INTS | NATS => NATS,
        BYTES..=LONGS | FLAGS => LONGS,
        t => t,
    };
    Some((t, n))
}

const fn list(t: Ty) -> bool {
    matches!(t, INTS..=ROWS | EMPTY | TEXT | TEXTS | TRY_INTS..=TRY_BYTES)
}

/// A successful result has the representation of its payload.
fn record(t: Ty) -> bool {
    matches!(payload(t).unwrap_or(t), RECORD..=END_RECORD)
}

const ANY: Ty = 1000;
/// The list type that a routine returns, and the type of its items.
const LIST: Ty = 1001;
const ITEM: Ty = 1002;
/// A length, a position or a flag, for which any large number is too large.
const INDEX: Ty = 1003;

fn signature(routine: Host) -> (&'static [Ty], Ty) {
    match routine {
        Host::ArgNat => (&[INDEX, NAT], NAT),
        Host::PrintWord => (&[U64], U64),
        Host::PrintInt => (&[INT], U64),
        Host::PrintText => (&[LONGS, INDEX], U64),
        Host::PrintFixed => (&[F64, INDEX], U64),
        Host::WriteBytes => (&[BYTES], U64),
        Host::Copy | Host::Slice => (&[LIST], LIST),
        Host::CopyState => (&[ANY], ANY),
        Host::RepeatWord => (&[ITEM, INDEX], LIST),
        Host::Array => (&[INDEX, INDEX], LIST),
        Host::Cons => (&[ITEM, LIST], LIST),
        Host::Concat => (&[LIST, LIST], LIST),
        Host::Swap | Host::Sublist | Host::Trim => (&[LIST, INDEX, INDEX], LIST),
        Host::Append => (&[LIST, ITEM], LIST),
        Host::SetWord => (&[LIST, INDEX, ITEM], LIST),
        Host::Sort => (&[LIST, LONGS], LIST),
        Host::SortNumbers => (&[LIST, NATS], LIST),
        Host::Checkpoint => (&[], U64),
        Host::Restore => (&[U64, ANY, ANY], U64),
        Host::Keep => (&[ANY, INDEX], U64),
        Host::KeepState => (&[ANY, U64], U64),
        Host::Floor => (&[F64], F64),
        Host::RoundWord => (&[U64], F64),
        Host::IntegerPart => (&[F64, INT, BOOL], INT),
        Host::RotateRight => (&[U32, INDEX], U32),
        Host::FromAscii => (&[BYTES, TEXT], TEXT),
        Host::NumberText => (&[INT, BOOL], TEXT),
        Host::SplitText => (&[TEXT, TEXT], TEXTS),
        Host::HexText => (&[BYTES], TEXT),
        Host::ReadLine => (&[LONGS], TEXT),
        Host::ReadAll => (&[LONGS], BYTES),
        // `Program::fits` compares the two types.
        Host::Flatten => (&[ANY], LIST),
        Host::RecordAlloc => (&[INDEX, INDEX], ANY),
        Host::UDivide | Host::Freeze | Host::CompareF64 => {
            unreachable!("only the back end calls {routine:?}")
        }
    }
}

/// The values defined on every path to the start of each block, or None if
/// no path reaches it.
fn available(f: &Ssa) -> Vec<Option<HashSet<Val>>> {
    let mut starts = vec![None; f.blocks.len()];
    starts[0] = Some(HashSet::new());
    let mut changed = true;
    while changed {
        changed = false;
        for (i, block) in f.blocks.iter().enumerate() {
            let Some(mut values) = starts[i].clone() else {
                continue;
            };
            values.extend(definitions(f, block));
            let next = match block.end {
                End::Return(_) => vec![],
                End::Jump(to, _) => vec![to],
                End::Branch(_, yes, no) => vec![yes, no],
            };
            for to in next {
                if let Some(old) = &mut starts[to.index()] {
                    let size = old.len();
                    old.retain(|v| values.contains(v));
                    changed |= old.len() != size;
                } else {
                    starts[to.index()] = Some(values.clone());
                    changed = true;
                }
            }
        }
    }
    starts
}

fn definitions(f: &Ssa, block: &Block) -> impl Iterator<Item = Val> {
    let code = f.code[block.range()].iter().map(|c| c.0);
    block.params().chain(code).filter(|&v| v != Val::NONE)
}

impl Ssa {
    fn ty(&self, v: Val) -> Ty {
        self.repr[v.index()].ty()
    }

    /// The last block returns, and no other does.
    fn results(&self) -> Check<&[Val]> {
        match self.blocks.last().map(|b| b.end) {
            Some(End::Return(args)) => Ok(self.args(args)),
            _ => Err("the last block doesn't return".into()),
        }
    }

    fn number(&self, v: Val, n: i64) -> bool {
        let num = |&(x, inst): &_| x == v && matches!(inst, Inst::Num(k) if k == n);
        self.code.iter().any(num)
    }

    /// Whether a value is only the new item of a list.
    fn replaces(&self, item: Val) -> bool {
        self.code.iter().all(|&(_, inst)| {
            let mut uses = 0;
            inst.inputs(&self.operands, |x| uses += usize::from(x == item));
            let set = matches!(inst, Inst::Host(Host::SetWord, args) if self.args(args)[2] == item);
            uses == usize::from(set)
        })
    }

    /// Whether a list only collects the lists of a `flat_map`.
    fn flattens(&self, list: Val) -> bool {
        self.code.iter().any(
            |(_, inst)| matches!(inst, Inst::Host(Host::Flatten, args) if self.args(*args) == [list]),
        )
    }
}

impl Program {
    fn function(&self, f: &Ssa) -> Check {
        ensure(!f.repr.contains(&Repr::PENDING), || "an open type".into())?;
        f.results()?;
        let mut all = HashSet::new();
        for v in f.blocks.iter().flat_map(|b| definitions(f, b)) {
            ensure(all.insert(v), || format!("{v:?} is defined twice"))?;
        }
        for (i, (block, start)) in f.blocks.iter().zip(available(f)).enumerate() {
            let known = start.ok_or_else(|| format!("no path reaches block {i}"))?;
            self.block(f, block, known)
                .map_err(|error| format!("block {i}: {error}"))?;
        }
        Ok(())
    }

    #[expect(clippy::too_many_lines, reason = "One pass checks a block in order.")]
    fn block(&self, f: &Ssa, block: &Block, mut known: HashSet<Val>) -> Check {
        known.extend(block.params());
        let defined = |known: &HashSet<Val>, v: Val| {
            ensure(known.contains(&v), || {
                format!("{v:?} is used before its definition")
            })
        };
        let code = &f.code[block.range()];
        for (i, &(v, inst)) in code.iter().enumerate() {
            let mut inputs = vec![];
            inst.inputs(&f.operands, |x| inputs.push(x));
            inputs.iter().try_for_each(|&x| defined(&known, x))?;
            let effect = matches!(inst, Inst::Retain(_) | Inst::Release(_) | Inst::Recycle(_));
            let ok = effect == (v == Val::NONE)
                && self.fits(f, v, inst)
                && self.second(f, &code[i..], i.checked_sub(1).map(|p| code[p].1));
            ensure(ok, || {
                let types: Vec<_> = inputs.iter().map(|&x| f.ty(x)).collect();
                format!("{v:?} = {inst:?} has inputs of types {types:?}")
            })?;
            known.insert(v);
        }
        match block.end {
            End::Return(args) => {
                ensure(
                    std::ptr::eq(block, &raw const f.blocks[f.blocks.len() - 1]),
                    || "returns before the last block".into(),
                )?;
                f.args(args).iter().try_for_each(|&v| defined(&known, v))
            }
            End::Branch(test, yes, no) => {
                defined(&known, test)?;
                let tag = matches!(f.ty(test), BOOL | STATUS | DATA)
                    || f.repr[test.index()] == Repr::NEVER;
                ensure(tag, || format!("{test:?} is not a condition"))?;
                ensure(
                    [yes, no]
                        .iter()
                        .all(|b| f.blocks[b.index()].params.is_empty()),
                    || "a branch passes no values".into(),
                )
            }
            End::Jump(to, args) => {
                ensure(to.index() != 0, || "jumps to the entry block".into())?;
                let (args, params) = (f.args(args), &f.blocks[to.index()]);
                ensure(args.len() == params.params.len(), || {
                    format!(
                        "passes {} values to {to:?}, which takes {}",
                        args.len(),
                        params.params.len()
                    )
                })?;
                for (p, &v) in params.params().zip(args) {
                    defined(&known, v)?;
                    // The start of a sum of doubles is the integer 0.
                    let zero = f.ty(p) == F64 && f.number(v, 0);
                    // An update of a missing item passes 0, which SetWord ignores.
                    let unused = fits(f.ty(v), INDEX) && f.replaces(p);
                    ensure(fits(f.ty(v), f.ty(p)) || zero || unused, || {
                        format!(
                            "passes {v:?} of type {} as {p:?} of type {}",
                            f.ty(v),
                            f.ty(p)
                        )
                    })?;
                }
                Ok(())
            }
        }
    }

    /// Whether the second result is read right after a call with two, and
    /// nowhere else.
    fn second(&self, f: &Ssa, code: &[(Val, Inst)], previous: Option<Inst>) -> bool {
        let result = |inst: Inst| match inst {
            Inst::Call(callee, _) => {
                let g = &self.functions[&callee.index()];
                g.results().ok()?.get(1).map(|&y| g.ty(y))
            }
            _ => None,
        };
        let read = matches!(code.get(1), Some((_, Inst::Second)));
        read == result(code[0].1).is_some()
            && (!matches!(code[0].1, Inst::Second)
                || previous
                    .and_then(result)
                    .is_some_and(|t| fits(t, f.ty(code[0].0))))
    }

    /// Whether an instruction's operands and result have the right types.
    #[expect(clippy::too_many_lines, reason = "Each instruction has one arm.")]
    fn fits(&self, f: &Ssa, v: Val, inst: Inst) -> bool {
        let is = |x: Val, t: Ty| fits(f.ty(x), t);
        match inst {
            // An error is -1 in the first word. Any second word is an unused 0.
            Inst::Num(-1) if record(f.ty(v)) || list(f.ty(v)) => true,
            Inst::Num(n) if f.repr[v.index()].exact() => (-SMALL..SMALL).contains(&n),
            Inst::Num(n) => n == 0 || is(v, INDEX) || is(v, F64),
            Inst::Numeral(..) => is(v, INDEX),
            Inst::Argc => is(v, U64),
            Inst::Literal(..) => list(f.ty(v)),
            Inst::Length(x) => list(f.ty(x)) && is(v, U64),
            Inst::Read(list, at) => is(at, INDEX) && item(f.ty(list)).is_some_and(|t| is(v, t)),
            Inst::Store(to, at, x) => {
                // Slot -1 is the length. A record's fields have their own types.
                let fits = match item(f.ty(to)) {
                    _ if f.number(at, -1) => is(x, INDEX),
                    None => record(f.ty(to)),
                    Some(t) => is(x, t) || list(f.ty(x)) && f.flattens(to),
                };
                fits && is(at, INDEX)
            }
            Inst::Field(x, _) => record(f.ty(x)) || f.ty(x) == DATA,
            Inst::Alloc(args, mask) => {
                let field = |(i, &x)| is(x, if mask >> i & 1 == 1 { DATA } else { INT });
                f.args(args).iter().enumerate().all(field) && is(v, DATA)
            }
            Inst::Retain(x) | Inst::Release(x) | Inst::Recycle(x) => is(x, DATA),
            Inst::Binary(op, a, b) => match op {
                _ if op.compares() => {
                    // A missing line is 0. A missing list or record and a failed read are -1.
                    let pointer = record(f.ty(a)) || list(f.ty(a));
                    let missing = pointer && f.number(b, -1) || f.ty(a) == TEXT && f.number(b, 0);
                    let numbers = is(a, INDEX) && is(b, INDEX);
                    is(v, BOOL) && (numbers || is(a, F64) && is(b, F64) || missing)
                }
                Bin::To => is(a, INDEX) && (is(v, INDEX) || is(v, F64)),
                Bin::Xor if is(v, F64) => is(a, F64) && f.number(b, i64::MIN),
                Bin::Shl | Bin::Shr => is(a, f.ty(v)) && is(b, INDEX),
                _ if matches!(f.ty(v), F64 | U8 | U16 | U32) => is(a, f.ty(v)) && is(b, f.ty(v)),
                // The compiler also counts with words, from a length that a program gave it.
                _ => is(a, INDEX) && is(b, INDEX) && is(v, INDEX),
            },
            Inst::Host(routine, args) => {
                let (params, result) = signature(routine);
                let expected = |t| match t {
                    LIST => f.ty(v),
                    ITEM => item(f.ty(v)).unwrap_or(ANY),
                    t => t,
                };
                let args = f.args(args);
                let related = match routine {
                    // A flat_map collects lists as words.
                    Host::Flatten => {
                        let lists = f.ty(args[0]);
                        lists == NUMS || item(lists).is_some_and(|t| is(v, t))
                    }
                    Host::RecordAlloc => record(f.ty(v)),
                    Host::CopyState => record(f.ty(v)) && is(args[0], f.ty(v)),
                    Host::KeepState => record(f.ty(args[0])),
                    _ => true,
                };
                related
                    && args.len() == params.len()
                    && args.iter().zip(params).all(|(&x, &t)| is(x, expected(t)))
                    && if result == LIST {
                        list(f.ty(v))
                    } else {
                        is(v, result)
                    }
            }
            Inst::Global(slot) => {
                let id = self.constants.get(usize::from(slot).wrapping_sub(1));
                id.is_some_and(|id| self.returns(*id, f.ty(v)))
            }
            Inst::Call(callee, args) => {
                let g = &self.functions[&callee.index()];
                let args = f.args(args);
                args.len() == g.arity()
                    && args
                        .iter()
                        .zip(g.blocks[0].params())
                        .all(|(&x, p)| is(x, g.ty(p)))
                    && self.returns(callee.index(), f.ty(v))
            }
            Inst::Second => true, // checked with its call
        }
    }

    /// Whether a function's first result can be used as `t`.
    fn returns(&self, id: usize, t: Ty) -> bool {
        let g = &self.functions[&id];
        g.results()
            .is_ok_and(|r| r.first().is_some_and(|&x| fits(g.ty(x), t)))
    }
}

#[test]
fn forward_results() {
    assert!(verify(
        "main.fn",
        r#"main!(h) -> h.run!(|{args}| (
  x = f(0)
  y = f(1)
  "${(x == y).select(1, 0)} ${(flag(0) == flag(1)).select(1, 0)}"
))
f(i) -> g(i)
g(i) -> if i == 0 then -0.0 else 0.0
flag(i) -> i == 0"#,
    ));
}

#[test]
fn filtered_sum_joins_doubles() {
    assert!(verify(
        "main.fn",
        r#"main!(h) -> h.run!(|{args}| (
  x = List.range(6).keep_if(|i| i < 4).map(|i| F64.round_of_nat(i)).sum()
  "${x.to_fixed(1)}"
))"#,
    ));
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
    assert!(verify("main.fn", &text));
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Each change has its own expected error."
)]
fn reject_broken_functions() {
    let text = "f : (Nat, F64) -> Nat
f(n, x) -> if n == 0 then n + 1 else (if x > 0.5 then n * 2 else n)
main!(h) -> h.exit!(U8.wrap(f(h.args!().size(), 1.5)))";
    let change = |edit: &dyn Fn(&mut Ssa)| {
        let mut program = build("main.fn", text).unwrap();
        let f = program.functions.get_mut(&1).unwrap();
        edit(f);
        program.function(&program.functions[&1])
    };
    change(&|_| ()).unwrap();
    let rejects = |edit: &dyn Fn(&mut Ssa), reason: &str| {
        let error = change(edit).unwrap_err();
        assert!(error.contains(reason), "{error}");
    };
    // The first arm's result, which the other arm never computes.
    let sum = |f: &Ssa| f.code[f.blocks[1].range()].last().unwrap().0;
    rejects(&|f| f.code.swap(0, 1), "before its definition");
    rejects(
        &|f| {
            let v = sum(f);
            f.blocks[2].end = End::Branch(v, BlockId::new(3), BlockId::new(4));
        },
        "before its definition",
    );
    rejects(&|f| f.code[1].0 = f.code[0].0, "defined twice");
    rejects(
        &|f| f.blocks.last_mut().unwrap().params.start -= 1,
        "defined twice",
    );
    rejects(
        &|f| f.blocks[1].end = End::Jump(BlockId::new(f.blocks.len() - 1), Args::default()),
        "passes 0 values",
    );
    rejects(
        &|f| {
            let double = Val::new(1);
            f.operands.push(double);
            let args = Args::new(f.operands.len() - 1..f.operands.len());
            f.blocks[1].end = End::Jump(BlockId::new(f.blocks.len() - 1), args);
        },
        "of type 7",
    );
    rejects(
        &|f| f.code[1].1 = Inst::Binary(Bin::Eq, Val::new(1), Val::new(0)),
        "inputs of types",
    );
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
                checked += usize::from(verify(path.to_str().unwrap(), &text));
            }
        }
    }
    eprintln!("{checked} programs");
    assert!(checked > 0);
}
