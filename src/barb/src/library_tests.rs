use super::budget::Budget;
use super::constant::OwnedConstant;
use super::evaluate::Evaluator;
use super::recognised::Recognised;
use super::*;
use num_bigint::BigUint;

/// The fixture's arithmetic, with a signed number (a sum carrying a
/// magnitude) and a pair of numbers (a product) over it.
struct Library {
    program: Program,
    recognised: Recognised,
}

impl Library {
    #[expect(
        clippy::too_many_lines,
        reason = "each definition written as its equations, in one fixture"
    )]
    fn new() -> Self {
        let library = fixture::Library::new();
        let (nat, zero, succ) = (library.nat, library.zero, library.succ);
        let (add, mul) = (library.add, library.mul);
        let mut p = library.program;
        let signed = p.declare_type("Signed");
        p.define_type(
            signed,
            &[constructor("Pos", &[nat]), constructor("NegSucc", &[nat])],
        );
        let (pos, neg) = (p.ctor_at(signed, 0), p.ctor_at(signed, 1));
        let pair = p.declare_type("Pair");
        p.define_type(pair, &[constructor("Pair", &[nat, nat])]);
        let both = p.ctor_at(pair, 0);

        // magnitude(Pos(n)) -> n
        // magnitude(NegSucc(n)) -> Succ(n)
        let magnitude = p.declare("magnitude", &[signed], nat);
        p.define(magnitude, |b, args| {
            b.match_(args[0], signed, |b, ctor, fields| {
                if ctor == pos {
                    fields[0]
                } else {
                    b.con(succ, &[fields[0]])
                }
            })
        });
        // negative(Zero) -> Pos(Zero)
        // negative(Succ(n)) -> NegSucc(n)
        let negative = p.declare("negative", &[nat], signed);
        p.define(negative, |b, args| {
            b.match_(args[0], nat, |b, ctor, fields| {
                if ctor == zero {
                    b.con(pos, &[args[0]])
                } else {
                    b.con(neg, &[fields[0]])
                }
            })
        });
        // negate(Pos(n)) -> negative(n)
        // negate(NegSucc(n)) -> Pos(Succ(n))
        let negate = p.declare("negate", &[signed], signed);
        p.define(negate, |b, args| {
            b.match_(args[0], signed, |b, ctor, fields| {
                if ctor == pos {
                    b.call(negative, &[fields[0]])
                } else {
                    let whole = b.con(succ, &[fields[0]]);
                    b.con(pos, &[whole])
                }
            })
        });
        // signed_mul(a, b): the product of the magnitudes, negative where
        // exactly one side is.
        let signed_mul = p.declare("signed_mul", &[signed, signed], signed);
        p.define(signed_mul, |b, args| {
            b.match_(args[0], signed, |b, left, a| {
                b.match_(args[1], signed, |b, right, c| {
                    let a = if left == pos {
                        a[0]
                    } else {
                        b.con(succ, &[a[0]])
                    };
                    let c = if right == pos {
                        c[0]
                    } else {
                        b.con(succ, &[c[0]])
                    };
                    let product = b.call(mul, &[a, c]);
                    if (left == pos) == (right == pos) {
                        b.con(pos, &[product])
                    } else {
                        b.call(negative, &[product])
                    }
                })
            })
        });
        // pair_swap(Pair(a, b)) -> Pair(b, a)
        let pair_swap = p.declare("pair_swap", &[pair], pair);
        p.define(pair_swap, |b, args| {
            b.match_(args[0], pair, |b, _, fields| {
                b.con(both, &[fields[1], fields[0]])
            })
        });
        // pair_sum(Pair(a, b)) -> add(a, b)
        let pair_sum = p.declare("pair_sum", &[pair], nat);
        p.define(pair_sum, |b, args| {
            b.match_(args[0], pair, |b, _, fields| {
                b.call(add, &[fields[0], fields[1]])
            })
        });
        // pair_scaled(Pair(a, b), n) -> Pair(mul(a, n), mul(b, n))
        let pair_scaled = p.declare("pair_scaled", &[pair, nat], pair);
        p.define(pair_scaled, |b, args| {
            b.match_(args[0], pair, |b, _, fields| {
                let first = b.call(mul, &[fields[0], args[1]]);
                let second = b.call(mul, &[fields[1], args[1]]);
                b.con(both, &[first, second])
            })
        });
        let main = p.declare("main", &[], nat);
        p.define(main, |b, _| b.con(zero, &[]));
        p.set_entry(main);

        validate(&p).unwrap();
        let recognised = arithmetic::recognise(&p);
        Self {
            program: p,
            recognised,
        }
    }

    fn function(&self, name: &str) -> FnId {
        FnId::at(
            self.program
                .functions()
                .iter()
                .position(|f| self.program.name(f.name) == name)
                .unwrap(),
        )
    }

    fn call(&self, name: &str, args: &[OwnedConstant]) -> OwnedConstant {
        let id = self.function(name);
        assert_eq!(
            self.program.params(id),
            args.iter().map(OwnedConstant::owner).collect::<Vec<_>>()
        );
        Evaluator {
            program: &self.program,
            recognised: &self.recognised,
        }
        .body(
            self.program.function(id).body().unwrap(),
            args.iter().cloned().map(Ok).collect(),
            &mut Budget::new(FoldLimits {
                max_depth: 512,
                ..FoldLimits::default()
            }),
        )
        .unwrap_or_else(|reason| panic!("cannot evaluate {name}: {reason:?}"))
    }

    fn natural(&self, n: impl Into<BigUint>) -> OwnedConstant {
        let owner = self.program.params(self.function("add"))[0];
        OwnedConstant::number(self.program.type_info(), owner, &n.into())
    }

    // Construct values independently of the library's own definitions.
    fn construct(&self, name: &str, fields: &[OwnedConstant]) -> OwnedConstant {
        let ctor = (0..self.program.types().len())
            .flat_map(|at| self.program.ctors(TypeId::at(at)))
            .find(|c| self.program.name(c.name) == name)
            .unwrap();
        let id = self
            .program
            .ctors(ctor.owner)
            .iter()
            .position(|c| c.name == ctor.name)
            .map(|tag| {
                self.program
                    .ctor_at(ctor.owner, u32::try_from(tag).unwrap())
            })
            .unwrap();
        OwnedConstant::build(
            self.program.type_info(),
            id,
            fields,
            &mut Budget::new(FoldLimits::default()),
        )
        .unwrap()
    }

    fn integer(&self, n: i64) -> OwnedConstant {
        if n < 0 {
            self.construct("NegSucc", &[self.natural(n.unsigned_abs() - 1)])
        } else {
            self.construct("Pos", &[self.natural(n.unsigned_abs())])
        }
    }

    fn pair(&self, a: impl Into<BigUint>, b: impl Into<BigUint>) -> OwnedConstant {
        self.construct("Pair", &[self.natural(a), self.natural(b)])
    }
}

fn same(actual: &OwnedConstant, expected: &OwnedConstant) {
    assert_eq!(actual.owner(), expected.owner());
    assert_eq!(actual.encoded(), expected.encoded());
}

/// Evaluation reads a definition's equations when nothing about it is
/// recognised, and answers what recognised arithmetic would.
#[test]
fn evaluates_without_arithmetic_recognition() {
    let mut lib = Library::new();
    lib.recognised = Recognised::default();
    for a in -3i64..=3 {
        for b in -3i64..=3 {
            let args = [lib.integer(a), lib.integer(b)];
            same(&lib.call("signed_mul", &args), &lib.integer(a * b));
        }
        let n = u32::try_from(a + 3).unwrap();
        same(&lib.call("negate", &[lib.integer(a)]), &lib.integer(-a));
        same(
            &lib.call("pair_sum", &[lib.pair(n, 2u32)]),
            &lib.natural(n + 2),
        );
        same(
            &lib.call("pair_swap", &[lib.pair(n, 2u32)]),
            &lib.pair(2u32, n),
        );
    }
}

#[test]
fn folds_aggregates_and_large_magnitudes() {
    let mut lib = Library::new();
    let huge = BigUint::from(1u8) << 100usize;
    let expected = lib.construct("Pos", &[lib.natural((&huge + 1u8) * (&huge + 1u8))]);
    let squared = lib.call(
        "signed_mul",
        &[
            lib.construct("NegSucc", &[lib.natural(huge.clone())]),
            lib.construct("NegSucc", &[lib.natural(huge.clone())]),
        ],
    );
    same(&squared, &expected);
    let cases = [
        (
            "signed_mul",
            vec![
                lib.construct("NegSucc", &[lib.natural(huge.clone())]),
                lib.construct("NegSucc", &[lib.natural(huge.clone())]),
            ],
        ),
        ("signed_mul", vec![lib.integer(3), lib.integer(-4)]),
        ("negate", vec![lib.integer(0)]),
        (
            "magnitude",
            vec![lib.construct("NegSucc", &[lib.natural(huge.clone())])],
        ),
        ("pair_swap", vec![lib.pair(1u32, 2u32)]),
        ("pair_sum", vec![lib.pair(huge, 5u32)]),
        (
            "pair_scaled",
            vec![
                lib.pair(3u32, 4u32),
                lib.natural(BigUint::from(1u8) << 64usize),
            ],
        ),
    ];
    assert_calls_fold(&mut lib, &cases);
}

fn assert_calls_fold(lib: &mut Library, cases: &[(&str, Vec<OwnedConstant>)]) {
    let mut probes = vec![];
    for (index, (name, args)) in cases.iter().enumerate() {
        let expected = lib.call(name, args);
        let called = lib.function(name);
        let probe = lib
            .program
            .declare(&format!("probe_{index}"), &[], expected.owner());
        let values: Vec<_> = args.iter().map(|v| lib.program.intern_owned(v)).collect();
        lib.program.define(probe, |b, _| {
            let args: Vec<_> = values.iter().map(|&v| b.known(v)).collect();
            b.call(called, &args)
        });
        probes.push((probe, expected));
    }
    for normalized in [false, true] {
        let mut program = lib.program.clone();
        if normalized {
            normalize_with_limits(&mut program, InlineLimits::default());
        }
        fold(&mut program);
        validate(&program).unwrap();
        for (id, expected) in &probes {
            let Expr::Static(value) = program.expr(program.function(*id).body().unwrap().tail)
            else {
                panic!("probe did not fold (normalized={normalized})");
            };
            same(
                &program
                    .constant(value)
                    .to_owned(&mut Budget::new(FoldLimits::default()))
                    .unwrap(),
                expected,
            );
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProbeNames {
    Standard,
    Renamed,
}

/// A probe over renamed types whose constructors are declared in another
/// order folds to what the same probe does over the usual ones.
#[test]
fn ignores_names_and_constructor_order() {
    for names in [ProbeNames::Standard, ProbeNames::Renamed] {
        let (mut program, probe) = naming_probe(names);
        normalize_with_limits(&mut program, InlineLimits::default());
        fold(&mut program);
        validate(&program).unwrap();
        let Expr::Static(value) = program.expr(program.function(probe).body().unwrap().tail) else {
            panic!("probe did not fold (names={names:?})");
        };
        let ConstantView::Natural(number) = program.constant(value).view() else {
            panic!("a natural");
        };
        assert_eq!(number.try_u64(), Ok(255), "names={names:?}");
    }
}

/// `magnitude(NegSucc(sub(add(k, one), one)))` for `k = 254`, over a number
/// type and a signed type that are, in the renamed case, called otherwise, with
/// their constructors declared the other way round and the arithmetic
/// called otherwise too.
#[expect(
    clippy::too_many_lines,
    reason = "the types, the arithmetic and the probe are one fixture"
)]
fn naming_probe(names: ProbeNames) -> (Program, FnId) {
    let name = |plain: &'static str, other: &'static str| {
        if names == ProbeNames::Renamed {
            other
        } else {
            plain
        }
    };
    let mut p = Program::default();
    let nat = p.declare_type(name("Nat", "Count"));
    let signed = p.declare_type(name("Signed", "Integer"));
    if names == ProbeNames::Renamed {
        p.define_type(nat, &[constructor("Next", &[nat]), constructor("Nil", &[])]);
        p.define_type(
            signed,
            &[constructor("Below", &[nat]), constructor("Above", &[nat])],
        );
    } else {
        p.define_type(
            nat,
            &[constructor("Zero", &[]), constructor("Succ", &[nat])],
        );
        p.define_type(
            signed,
            &[constructor("Pos", &[nat]), constructor("NegSucc", &[nat])],
        );
    }
    let tag = u32::from(names == ProbeNames::Renamed);
    let (zero, succ) = (p.ctor_at(nat, tag), p.ctor_at(nat, 1 - tag));
    let (pos, neg) = (p.ctor_at(signed, tag), p.ctor_at(signed, 1 - tag));

    let add = p.declare(name("add", "plus"), &[nat, nat], nat);
    p.define(add, |b, args| {
        b.match_(args[1], nat, |b, ctor, fields| {
            if ctor == zero {
                args[0]
            } else {
                let rest = b.call(add, &[args[0], fields[0]]);
                b.con(succ, &[rest])
            }
        })
    });
    let sub = p.declare(name("sub", "minus"), &[nat, nat], nat);
    p.define(sub, |b, args| {
        b.match_(args[0], nat, |b, ctor, left| {
            if ctor == zero {
                return b.con(zero, &[]);
            }
            b.match_(args[1], nat, |b, ctor, right| {
                if ctor == zero {
                    b.con(succ, &[left[0]])
                } else {
                    b.call(sub, &[left[0], right[0]])
                }
            })
        })
    });
    let magnitude = p.declare(name("magnitude", "size"), &[signed], nat);
    p.define(magnitude, |b, args| {
        b.match_(args[0], signed, |b, ctor, fields| {
            if ctor == pos {
                fields[0]
            } else {
                b.con(succ, &[fields[0]])
            }
        })
    });
    let k = p.intern_number(nat, 254).unwrap();
    let probe = p.declare("probe", &[], nat);
    p.define(probe, |b, _| {
        let zero_value = b.con(zero, &[]);
        let one = b.con(succ, &[zero_value]);
        let k = b.known(k);
        let up = b.call(add, &[k, one]);
        let back = b.call(sub, &[up, one]);
        let negative = b.con(neg, &[back]);
        b.call(magnitude, &[negative])
    });
    p.set_entry(probe);
    (p, probe)
}

/// A list of naturals, with `nth(list, n)`, its element at `n` or zero
/// past its end, and `count_down(n, rest)`, the naturals below `n`
/// counted up and put before `rest`, one element at a time.
struct Lists {
    program: Program,
    recognised: Recognised,
    list: TypeId,
    nth: FnId,
    count_down: FnId,
}

impl Lists {
    fn new() -> Self {
        let library = fixture::Library::new();
        let (nat, zero) = (library.nat, library.zero);
        let mut p = library.program;
        let list = p.declare_type("List");
        p.define_type(
            list,
            &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
        );
        let nth = Self::nth(&mut p, nat, zero, list);
        let count_down = Self::count_down(&mut p, nat, zero, list);
        let main = p.declare("main", &[], nat);
        p.define(main, |b, _| b.con(zero, &[]));
        p.set_entry(main);
        validate(&p).unwrap();
        let recognised = arithmetic::recognise(&p);
        Self {
            program: p,
            recognised,
            list,
            nth,
            count_down,
        }
    }

    fn nth(p: &mut Program, nat: TypeId, zero: CtorId, list: TypeId) -> FnId {
        let nil = p.ctor_at(list, 0);
        let nth = p.declare("nth", &[list, nat], nat);
        p.define(nth, |b, args| {
            b.match_(args[0], list, |b, ctor, element| {
                if ctor == nil {
                    return b.con(zero, &[]);
                }
                b.match_(args[1], nat, |b, ctor, less| {
                    if ctor == zero {
                        element[0]
                    } else {
                        b.call(nth, &[element[1], less[0]])
                    }
                })
            })
        });
        nth
    }

    fn count_down(p: &mut Program, nat: TypeId, zero: CtorId, list: TypeId) -> FnId {
        let cons = p.ctor_at(list, 1);
        let count_down = p.declare("count_down", &[nat, list], list);
        p.define(count_down, |b, args| {
            b.match_(args[0], nat, |b, ctor, less| {
                if ctor == zero {
                    args[1]
                } else {
                    let longer = b.con(cons, &[less[0], args[1]]);
                    b.call(count_down, &[less[0], longer])
                }
            })
        });
        count_down
    }

    fn call(
        &self,
        function: FnId,
        args: &[OwnedConstant],
        budget: &mut Budget,
    ) -> Result<OwnedConstant, evaluate::CannotFold> {
        Evaluator {
            program: &self.program,
            recognised: &self.recognised,
        }
        .call(function, args.to_vec(), budget)
    }

    fn natural(&self, n: u64) -> OwnedConstant {
        let owner = self.program.params(self.nth)[1];
        OwnedConstant::number(self.program.type_info(), owner, &BigUint::from(n))
    }

    /// The naturals below `n`, counted up, written whole.
    fn counted(&mut self, n: u8) -> OwnedConstant {
        let bytes: Vec<u8> = (0..n).collect();
        let known = self.program.intern_byte_spine(self.list, &bytes).unwrap();
        self.program
            .constant(known)
            .to_owned(&mut Budget::unlimited())
            .unwrap()
    }
}

/// How much of `limits` evaluating `function` spends, or why it stops.
fn spent(
    lists: &Lists,
    function: FnId,
    args: &[OwnedConstant],
    limits: FoldLimits,
) -> Result<(OwnedConstant, u64), evaluate::CannotFold> {
    let mut budget = Budget::new(limits);
    let value = lists.call(function, args, &mut budget)?;
    Ok((value, limits.work - budget.remaining))
}

/// Walking down a known list to an element shares what is left at each
/// step rather than copying it: the walk costs the steps, not the steps
/// times the list's size.
#[test]
fn walks_a_list_in_steps_of_its_length() {
    let mut lists = Lists::new();
    let list = lists.counted(250);
    let limits = FoldLimits::default();
    for at in [10, 100, 249] {
        let (value, _) = spent(
            &lists,
            lists.nth,
            &[list.clone(), lists.natural(at)],
            limits,
        )
        .unwrap();
        same(&value, &lists.natural(at));
    }
    // The same hundred steps down a list two and a half times as long cost
    // about the same; a copy of the rest at each step would cost about
    // three times as much.
    let shorter = lists.counted(100);
    let costs: Vec<_> = [shorter, list.clone()]
        .into_iter()
        .map(|list| {
            spent(&lists, lists.nth, &[list, lists.natural(99)], limits)
                .unwrap()
                .1
        })
        .collect();
    assert!(costs[1] * 2 < costs[0] * 3, "{costs:?}");
    // Past the end there is no element.
    let (value, _) = spent(
        &lists,
        lists.nth,
        &[list.clone(), lists.natural(400)],
        limits,
    )
    .unwrap();
    same(&value, &lists.natural(0));
    // A list too large to hold is refused whether it is copied or shared.
    let small = FoldLimits {
        max_bytes: 100,
        ..limits
    };
    assert_eq!(
        spent(&lists, lists.nth, &[list, lists.natural(249)], small).unwrap_err(),
        evaluate::CannotFold::Limit(LimitExceeded::ValueSize)
    );
}

/// A list built an element at a time holds what it was put before rather
/// than copying it, and reads back as the same list written whole.
#[test]
fn builds_a_list_in_steps_of_its_length() {
    let mut lists = Lists::new();
    let nil = OwnedConstant::build(
        lists.program.type_info(),
        lists.program.ctor_at(lists.list, 0),
        &[],
        &mut Budget::unlimited(),
    )
    .unwrap();
    let limits = FoldLimits::default();
    let (built, cost) = spent(
        &lists,
        lists.count_down,
        &[lists.natural(250), nil.clone()],
        limits,
    )
    .unwrap();
    same(&built, &lists.counted(250));
    // Twice as long costs about twice as much; a copy of the rest at each
    // step would make it about four times.
    let (_, half) = spent(
        &lists,
        lists.count_down,
        &[lists.natural(125), nil.clone()],
        limits,
    )
    .unwrap();
    assert!(cost < half * 3, "{half} then {cost}");
    // Walking what was built finds each element where it was put.
    for at in [0, 1, 70, 249] {
        let (value, _) = spent(
            &lists,
            lists.nth,
            &[built.clone(), lists.natural(at)],
            limits,
        )
        .unwrap();
        same(&value, &lists.natural(at));
    }
    // And a rest of one is what remains of the other, shared or not.
    let (short, _) = spent(&lists, lists.count_down, &[lists.natural(3), nil], limits).unwrap();
    same(&short, &lists.counted(3));
}

/// For each of `calls`, a definition taking nothing that calls the named
/// function on known values; whether each became a value once folded
/// within `limits`.
fn folded(
    lists: &mut Lists,
    calls: &[(String, FnId, Vec<OwnedConstant>)],
    limits: FoldLimits,
) -> Vec<bool> {
    let ids: Vec<_> = calls
        .iter()
        .map(|(name, function, args)| {
            let result = lists.program.function(*function).result;
            let id = lists.program.declare(name, &[], result);
            let args: Vec<_> = args
                .iter()
                .map(|value| lists.program.intern_owned(value))
                .collect();
            lists.program.define(id, |b, _| {
                let args: Vec<_> = args.iter().map(|&value| b.known(value)).collect();
                b.call(*function, &args)
            });
            id
        })
        .collect();
    normalize::fold_with_limits(&mut lists.program, limits);
    ids.iter()
        .map(|&id| {
            let body = lists.program.function(id).body().unwrap();
            matches!(lists.program.expr(body.tail), Expr::Static(..))
        })
        .collect()
}

impl Lists {
    fn nil(&self) -> OwnedConstant {
        OwnedConstant::build(
            self.program.type_info(),
            self.program.ctor_at(self.list, 0),
            &[],
            &mut Budget::unlimited(),
        )
        .unwrap()
    }
}

/// A list built from a few small values, such as a table filled in by a
/// loop, is left to be built: as a value it would be larger than the code
/// that makes it. A short one, or an element read from a long one, folds.
#[test]
fn leaves_a_large_built_value_to_be_computed() {
    let mut lists = Lists::new();
    let long = lists.counted(250);
    let calls = [
        (
            "short",
            lists.count_down,
            vec![lists.natural(3), lists.nil()],
        ),
        (
            "long",
            lists.count_down,
            vec![lists.natural(300), lists.nil()],
        ),
        ("read", lists.nth, vec![long, lists.natural(200)]),
    ]
    .map(|(name, function, args)| (name.to_owned(), function, args));
    assert_eq!(
        folded(&mut lists, &calls, FoldLimits::default()),
        [true, false, true]
    );
}

/// A call declined for want of work is not tried again by the next
/// definition making it with no more to spend, so the pass has work left
/// for what does fold.
#[test]
fn remembers_a_declined_call() {
    let mut lists = Lists::new();
    let long = lists.counted(250);
    let mut calls: Vec<_> = (0..10)
        .map(|at| {
            let args = vec![long.clone(), lists.natural(249)];
            (format!("far_{at}"), lists.nth, args)
        })
        .collect();
    calls.push(("near".to_owned(), lists.nth, vec![long, lists.natural(2)]));
    let per_function = 2000;
    let limits = FoldLimits {
        work: per_function * 3,
        work_per_function: per_function,
        ..FoldLimits::default()
    };
    let folded = folded(&mut lists, &calls, limits);
    assert_eq!(folded[..10], [false; 10]);
    assert!(folded[10], "the pass kept work for the last");
}

/// How many calls are left in each of some definitions once folded. Each reads
/// the last element of a list of 250, after as many earlier ones as `earlier`
/// says for it. `limits` is given what reading the last takes.
fn reads_left(earlier: &[usize], limits: impl Fn(u64) -> FoldLimits) -> Vec<usize> {
    let mut lists = Lists::new();
    let long = lists.counted(250);
    let last = [long.clone(), lists.natural(249)];
    let (_, whole) = spent(&lists, lists.nth, &last, FoldLimits::default()).unwrap();
    let positions: Vec<_> = (200..250).map(|at| lists.natural(at)).collect();
    let program = &mut lists.program;
    let [nil, cons] = [0, 1].map(|at| program.ctor_at(lists.list, at));
    let long = program.intern_owned(&long);
    let positions: Vec<_> = positions
        .iter()
        .map(|at| program.intern_owned(at))
        .collect();
    let mut definitions = Vec::new();
    for &count in earlier {
        let reads = program.declare("reads", &[], lists.list);
        program.define(reads, |b, _| {
            let read: Vec<_> = positions[..count]
                .iter()
                .chain(positions.last())
                .map(|&at| {
                    let args = [b.known(long), b.known(at)];
                    b.call(lists.nth, &args)
                })
                .collect();
            let end = b.con(nil, &[]);
            read.into_iter()
                .rfold(end, |rest, element| b.con(cons, &[element, rest]))
        });
        definitions.push(reads);
    }
    normalize::fold_with_limits(program, limits(whole));
    definitions
        .into_iter()
        .map(|reads| {
            let body = program.function(reads).body().unwrap();
            walk::within(program, body)
                .filter(|&expr| matches!(program.expr(expr), Expr::Call(..)))
                .count()
        })
        .collect()
}

/// What gives a value takes nothing from its definition: ten reads that each
/// take most of its allowance all fold, and so does one after them. The
/// definitions after it have as much to fold with.
#[test]
fn charges_a_definition_only_for_what_is_declined() {
    let within = |whole| FoldLimits {
        work_per_function: whole + whole / 4,
        ..FoldLimits::default()
    };
    assert_eq!(reads_left(&[10, 0, 1], within), [0, 0, 0]);
}

/// The pass still pays for every value, so what may be spent has an end.
#[test]
fn charges_the_pass_for_every_value() {
    let within = |whole| FoldLimits {
        work: 3 * whole,
        work_per_function: whole + whole / 4,
        ..FoldLimits::default()
    };
    let left = reads_left(&[10, 0], within);
    assert!(
        (5..11).contains(&left[0]),
        "{left:?} left of eleven and one"
    );
    assert_eq!(left[1], 1, "the pass has nothing left for the second");
}
