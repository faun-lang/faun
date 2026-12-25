use super::tests::{World, host};
use super::*;
use crate::ir::test_support::CELLS;
use crate::platform::Routines;
use barb::constructor;
use barb::fixture::Library;
use barb::parameter;

fn bodies(program: &Program) -> usize {
    program
        .functions()
        .iter()
        .filter_map(Function::body)
        .count()
}

fn externals(program: &Program) -> usize {
    program
        .functions()
        .iter()
        .filter_map(Function::external)
        .count()
}

fn routines() -> Routines {
    Routines::builtin().with_word(64)
}

fn lower_program(source: &barb::Program) -> Result<Program, String> {
    lower_built(&source.clone(), &routines())
}

/// A library with arithmetic, the host, a byte stored as eight flags and a
/// signed number stored as a sum, with a few conversions. Each test adds its
/// own entry.
struct Standard {
    library: Library,
    world: World,
    pos: barb::CtorId,
    u8_zero: barb::FnId,
    u8_ones: barb::FnId,
    u8_to_nat: barb::FnId,
    u8_from_nat: barb::FnId,
    int_from_nat: barb::FnId,
    int_abs: barb::FnId,
    int_negate: barb::FnId,
}

impl Standard {
    #[expect(
        clippy::too_many_lines,
        reason = "one definition per conversion, in the order a library declares them"
    )]
    fn new() -> Self {
        let mut library = Library::new();
        let world = host(&mut library.program, library.nat);
        let (nat, bool_) = (library.nat, library.bool_);
        let (zero, succ, yes, no) = (library.zero, library.succ, library.true_, library.false_);
        let (add, div, modulo, equals) = (library.add, library.div, library.modulo, library.equals);
        let (one, two) = (library.number(1), library.number(2));
        let p = &mut library.program;
        let u8_type = p.declare_type("U8");
        p.define_type(u8_type, &[constructor("U8", &[bool_; 8])]);
        let byte = p.ctor_at(u8_type, 0);
        let int = p.declare_type("Int");
        p.define_type(
            int,
            &[constructor("Pos", &[nat]), constructor("NegSucc", &[nat])],
        );
        let (pos, neg) = (p.ctor_at(int, 0), p.ctor_at(int, 1));

        let flags = |p: &mut barb::Program, name: &str, flag: barb::CtorId| {
            let id = p.declare(name, &[], u8_type);
            p.define(id, |b, _| {
                let flags: Vec<_> = (0..8).map(|_| b.con(flag, &[])).collect();
                b.con(byte, &flags)
            });
            id
        };
        let u8_zero = flags(p, "u8_zero", no);
        let u8_ones = flags(p, "u8_ones", yes);

        // digit(False, n) -> add(n, n); digit(True, n) -> Succ(add(n, n))
        let digit = p.declare("u8_digit", &[bool_, nat], nat);
        p.define(digit, |b, args| {
            let doubled = b.call(add, &[args[1], args[1]]);
            b.match_(args[0], bool_, |b, ctor, _| {
                if ctor == yes {
                    b.con(succ, &[doubled])
                } else {
                    doubled
                }
            })
        });
        let u8_to_nat = p.declare("u8_to_nat", &[u8_type], nat);
        p.define(u8_to_nat, |b, args| {
            b.match_(args[0], u8_type, |b, _, flags| {
                let mut value = b.con(zero, &[]);
                for &flag in flags.iter().rev() {
                    value = b.call(digit, &[flag, value]);
                }
                value
            })
        });

        // Reads the low bit after each of eight halvings, lowest bit first.
        let low_bit = p.declare("u8_low_bit", &[nat], bool_);
        p.define(low_bit, |b, args| {
            let two = b.known(two);
            let rest = b.call(modulo, &[args[0], two]);
            let one = b.known(one);
            b.call(equals, &[rest, one])
        });
        let u8_from_nat = p.declare("u8_from_nat_wrapping", &[nat], u8_type);
        p.define(u8_from_nat, |b, args| {
            let two = b.known(two);
            let mut remaining = args[0];
            let mut flags = Vec::with_capacity(8);
            for _ in 0..8 {
                flags.push(b.call(low_bit, &[remaining]));
                remaining = b.call(div, &[remaining, two]);
            }
            b.con(byte, &flags)
        });

        let int_from_nat = p.declare("int_from_nat", &[nat], int);
        p.define(int_from_nat, |b, args| b.con(pos, &[args[0]]));
        let int_abs = p.declare("int_abs", &[int], nat);
        p.define(int_abs, |b, args| {
            b.match_(args[0], int, |b, ctor, fields| {
                if ctor == pos {
                    fields[0]
                } else {
                    b.con(succ, &[fields[0]])
                }
            })
        });
        // int_negate(Pos(Zero)) -> Pos(Zero); int_negate(Pos(Succ(n))) ->
        // NegSucc(n); int_negate(NegSucc(n)) -> Pos(Succ(n))
        let int_negate = p.declare("int_negate", &[int], int);
        p.define(int_negate, |b, args| {
            b.match_(args[0], int, |b, ctor, fields| {
                if ctor == neg {
                    let magnitude = b.con(succ, &[fields[0]]);
                    return b.con(pos, &[magnitude]);
                }
                b.match_(fields[0], nat, |b, ctor, below| {
                    if ctor == zero {
                        b.con(pos, &[fields[0]])
                    } else {
                        b.con(neg, &[below[0]])
                    }
                })
            })
        });
        Self {
            library,
            world,
            pos,
            u8_zero,
            u8_ones,
            u8_to_nat,
            u8_from_nat,
            int_from_nat,
            int_abs,
            int_negate,
        }
    }

    /// Declares the entry, `main!(host)`, with the body that `body` builds.
    fn main(
        mut self,
        body: impl FnOnce(&mut barb::Builder<'_>, barb::Atom, &Self) -> barb::Atom,
    ) -> barb::Program {
        let world = &self.world;
        let main = self.library.program.declare_named(
            "main!",
            &[parameter("host", world.host)],
            world.never,
        );
        let mut program = std::mem::take(&mut self.library.program);
        program.define(main, |b, args| body(b, args[0], &self));
        program.set_entry(main);
        barb::test_support::validate(&program).unwrap();
        program
    }

    fn exit(&self, b: &mut barb::Builder<'_>, host: barb::Atom, status: barb::Atom) -> barb::Atom {
        b.call(self.world.exit, &[host, status])
    }

    fn exit_zero(&self, b: &mut barb::Builder<'_>, host: barb::Atom) -> barb::Atom {
        let zero = b.con(self.library.zero, &[]);
        self.exit(b, host, zero)
    }

    /// Builds the number `n` out of constructors.
    fn nat(&self, b: &mut barb::Builder<'_>, n: u64) -> barb::Atom {
        let mut value = b.con(self.library.zero, &[]);
        for _ in 0..n {
            value = b.con(self.library.succ, &[value]);
        }
        value
    }
}

#[test]
fn skips_unused_library_representations() {
    let source = Standard::new().main(|b, host, s| {
        let n = b.call(s.world.input, &[host]);
        let two = s.nat(b, 2);
        let rest = b.call(s.library.modulo, &[n, two]);
        s.exit(b, host, rest)
    });
    let mut optimized = source.clone();
    barb::test_support::schedule(&mut optimized);
    for machine in [
        lower_program(&source).unwrap(),
        crate::lower_built_to_machine_ir(&optimized, &routines()).unwrap(),
    ] {
        validate(&machine).unwrap();
        assert_eq!(bodies(&machine), 1, "only main is emitted");
        assert_eq!(externals(&machine), 2, "input and exit are retained");
    }
}

/// Builds two numbers through the library: 255, from a byte with all eight
/// flags set, and 1, from the magnitude of minus one.
fn statuses(b: &mut barb::Builder<'_>, s: &Standard) -> [barb::Atom; 2] {
    let ones = b.call(s.u8_ones, &[]);
    let byte = b.call(s.u8_to_nat, &[ones]);
    let one = s.nat(b, 1);
    let positive = b.con(s.pos, &[one]);
    let negative = b.call(s.int_negate, &[positive]);
    let magnitude = b.call(s.int_abs, &[negative]);
    [byte, magnitude]
}

#[test]
fn skips_runtime_representation_after_folding_library_call() {
    let mut source = Standard::new().main(|b, host, s| {
        let [byte, magnitude] = statuses(b, s);
        let sum = b.call(s.library.add, &[byte, magnitude]);
        s.exit(b, host, sum)
    });
    barb::test_support::fold(&mut source);
    // The old function bodies and types are still in the arenas, but the
    // callers now hold naturals and don't use them.
    let machine = lower_program(&source).unwrap();
    assert_eq!(bodies(&machine), 1);
    assert_eq!(externals(&machine), 1);
}

#[test]
fn removes_folded_library_temporaries() {
    for (which, expected) in [(0, 255), (1, 1), (2, 256)] {
        let source = Standard::new().main(|b, host, s| {
            let [byte, magnitude] = statuses(b, s);
            let status = match which {
                0 => byte,
                1 => magnitude,
                _ => b.call(s.library.add, &[byte, magnitude]),
            };
            s.exit(b, host, status)
        });
        let mut optimized = source.clone();
        barb::test_support::schedule(&mut optimized);
        let machine = crate::lower_built_to_machine_ir(&optimized, &routines()).unwrap();
        validate(&machine).unwrap();
        assert_eq!(bodies(&machine), 1);
        assert_eq!(externals(&machine), 1, "only exit remains");
        assert!(
            machine
                .every(machine.function(machine.entry()).body().unwrap())
                .any(|op| matches!(op, Op::Constant { value, .. } if *value == expected))
        );
        // Skip the cleanup that would remove what folding left behind.
        let mut uncleaned = source;
        barb::test_support::structural(&mut uncleaned);
        barb::test_support::normalize(&mut uncleaned);
        barb::test_support::fold(&mut uncleaned);
        let uncleaned = crate::lower_built_to_machine_ir(&uncleaned, &routines()).unwrap();
        validate(&uncleaned).unwrap();
    }
}

/// A sum of numbers is held as a tag and slots, and no cell is built. Each slot
/// is as wide as the widest leaf that any constructor stores there. A
/// projection reads a leaf back at the class of its field.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture declares its types, builds its values, and checks the signature"
)]
fn sizes_tagged_union_slots_for_constructed_values() {
    let mut standard = Standard::new();
    let (nat, zero) = (standard.library.nat, standard.library.zero);
    let p = &mut standard.library.program;
    let pair = p.declare_type("Pair");
    p.define_type(
        pair,
        &[
            constructor("NoPair", &[]),
            constructor("MkPair", &[nat, nat]),
        ],
    );
    let mk_pair = p.ctor_at(pair, 1);
    let first = p.declare("first", &[pair], nat);
    p.define(first, |b, args| {
        b.match_(args[0], pair, |b, ctor, fields| {
            if ctor == mk_pair {
                fields[0]
            } else {
                b.con(zero, &[])
            }
        })
    });
    let source = standard.main(|b, host, s| {
        let n = b.call(s.world.input, &[host]);
        let zero_value = b.con(s.library.zero, &[]);
        let pair = b.con(mk_pair, &[n, zero_value]);
        let n = b.call(first, &[pair]);
        let two = s.nat(b, 2);
        let rest = b.call(s.library.modulo, &[n, two]);
        s.exit(b, host, rest)
    });
    let machine = lower_program(&source).unwrap();
    validate(&machine).unwrap();
    let rendered = machine.render();
    assert!(
        !machine.ops.iter().any(|op| matches!(op, Op::Cell { .. })),
        "{rendered}"
    );
    let first = machine
        .functions()
        .iter()
        .find(|function| machine.name(function.name) == "first")
        .unwrap();
    // The tag, then a slot for the byte that was read and one for the zero
    // beside it.
    assert_eq!(
        machine.signature(first.params),
        [
            Class::fixed(1),
            Class::Bounded(barb::Bounds {
                low: 0,
                high: Some(511)
            }),
            Class::fixed(0)
        ],
        "{rendered}"
    );
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RoundTrip {
    Byte,
    Signed,
}

/// Converts a number to a byte and back, or to a signed number and back to its
/// magnitude. The program exits with zero in both cases.
fn runtime_product(conversion: RoundTrip) -> barb::Program {
    Standard::new().main(|b, host, s| {
        let n = b.call(s.world.input, &[host]);
        if conversion == RoundTrip::Byte {
            let byte = b.call(s.u8_from_nat, &[n]);
            b.call(s.u8_to_nat, &[byte]);
        } else {
            let signed = b.call(s.int_from_nat, &[n]);
            b.call(s.int_abs, &[signed]);
        }
        s.exit_zero(b, host)
    })
}

#[test]
fn lowers_runtime_products_in_default_pipeline() {
    for conversion in [RoundTrip::Byte, RoundTrip::Signed] {
        let mut source = runtime_product(conversion);
        barb::test_support::schedule(&mut source);
        let machine = crate::lower_built_to_machine_ir(&source, &routines()).unwrap();
        validate(&machine).unwrap();
    }
}

/// A byte is a product of eight flags, and a signed number is a sum. Both are
/// held without a cell. Lowering keeps the calls even though nothing uses their
/// results.
#[test]
fn preserves_unused_bindings_when_lowering_products_and_sums() {
    let zero_byte = Standard::new().main(|b, host, s| {
        b.call(s.u8_zero, &[]);
        s.exit_zero(b, host)
    });
    for (source, cells) in [
        (runtime_product(RoundTrip::Byte), false),
        (runtime_product(RoundTrip::Signed), false),
        (zero_byte, false),
    ] {
        let machine = lower_program(&source).unwrap();
        validate(&machine).unwrap();
        assert_eq!(
            machine.ops.iter().any(|op| matches!(op, Op::Cell { .. })),
            cells,
            "{}",
            machine.render()
        );
        assert!(
            bodies(&machine) > 1,
            "the library calls are lowered, not erased"
        );
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Selection {
    Nat,
    Bool,
}

/// Declares `select!(host, x)`, which exits with zero if `x` was built by the
/// constructor `good`, and otherwise evaluates a byte's value. `main!` passes
/// it a value built by the constructor `argument`.
fn selected(owner_type: Selection, good: usize, argument: usize) -> barb::Program {
    let mut standard = Standard::new();
    let lib = &standard.library;
    let (owner, tags) = if owner_type == Selection::Nat {
        (lib.nat, [lib.zero, lib.succ])
    } else {
        (lib.bool_, [lib.false_, lib.true_])
    };
    let (exit, zero) = (standard.world.exit, lib.zero);
    let (u8_zero, u8_to_nat) = (standard.u8_zero, standard.u8_to_nat);
    let host_type = standard.world.host;
    let p = &mut standard.library.program;
    let select = p.declare_named(
        "select!",
        &[parameter("host", host_type), parameter("x", owner)],
        standard.world.never,
    );
    p.define(select, |b, args| {
        b.match_(args[1], owner, |b, ctor, _| {
            if ctor == tags[good] {
                let zero_value = b.con(zero, &[]);
                b.call(exit, &[args[0], zero_value])
            } else {
                let byte = b.call(u8_zero, &[]);
                let value = b.call(u8_to_nat, &[byte]);
                b.call(exit, &[args[0], value])
            }
        })
    });
    standard.main(|b, host, s| {
        let value = if owner_type == Selection::Nat {
            s.nat(b, u64::try_from(argument).unwrap())
        } else {
            b.con(tags[argument], &[])
        };
        b.call(select, &[host, value])
    })
}

#[test]
fn skips_storage_and_functions_in_impossible_arms() {
    // The arguments are `Zero`, `Succ(Zero)` and `True`.
    for (owner_type, good, argument) in [
        (Selection::Nat, 0, 0),
        (Selection::Nat, 1, 1),
        (Selection::Bool, 1, 1),
    ] {
        let source = selected(owner_type, good, argument);
        // Nothing is folded or inlined here. Finding functions, demanding types
        // and writing branches must all agree about what is reachable.
        let machine = lower_program(&source).unwrap();
        assert_eq!(bodies(&machine), 2, "main and select only");
        assert_eq!(externals(&machine), 1);
    }
}

#[test]
fn skips_representing_recognized_bodies() {
    let routines = routines();
    let mut source = barb::Program::default();
    let nat = source.declare_type("Nat");
    source.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let int = source.declare_type("Int");
    let fields = [nat];
    let variants = [constructor("Pos", &fields), constructor("NegSucc", &fields)];
    source.define_type(int, &variants);
    let zero = source.ctor_at(nat, 0);
    let succ = source.ctor_at(nat, 1);
    let pos = source.ctor_at(int, 0);
    let world = host(&mut source, nat);
    // add(a, Zero) -> ignored = Pos(a) a
    // add(a, Succ(b)) -> Succ(add(a, b))
    let add = source.declare("add", &[nat, nat], nat);
    source.define(add, |b, args| {
        b.match_(args[1], nat, |b, ctor, fields| {
            if ctor == zero {
                b.con(pos, &[args[0]]);
                args[0]
            } else {
                let rest = b.call(add, &[args[0], fields[0]]);
                b.con(succ, &[rest])
            }
        })
    });
    let main = source.declare_named("main!", &[parameter("host", world.host)], world.never);
    source.define(main, |b, args| {
        let n = b.call(world.input, &[args[0]]);
        let zero_value = b.con(zero, &[]);
        let sum = b.call(add, &[n, zero_value]);
        b.call(world.exit, &[args[0], sum])
    });
    source.set_entry(main);
    let facts = barb::test_support::analyze(&source);
    assert_eq!(facts.operation(add), Some(barb::Operation::Add));
    let machine = lower_built(&source, &routines).unwrap();
    assert_eq!(bodies(&machine), 1, "add becomes an instruction");
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "declare the leaving routine, then lower both ways of leaving"
)]
fn skips_values_after_nonreturning_binding() {
    for leaves_through_stop in [false, true] {
        let mut standard = Standard::new();
        let (nat, zero, exit, host_type) = (
            standard.library.nat,
            standard.library.zero,
            standard.world.exit,
            standard.world.host,
        );
        let p = &mut standard.library.program;
        // stop!(h, Zero) -> exit!(h, Zero); stop!(h, Succ(n)) -> exit!(h, Zero)
        let stop = p.declare_named(
            "stop!",
            &[parameter("host", host_type), parameter("n", nat)],
            standard.world.never,
        );
        p.define(stop, |b, args| {
            b.match_(args[1], nat, |b, _, _| {
                let zero_value = b.con(zero, &[]);
                b.call(exit, &[args[0], zero_value])
            })
        });
        let source = standard.main(|b, host, s| {
            let count = b.call(s.world.input, &[host]);
            let zero_value = b.con(s.library.zero, &[]);
            let n = b.call(s.library.add, &[count, zero_value]);
            if leaves_through_stop {
                b.call(stop, &[host, n]);
            } else {
                s.exit_zero(b, host);
            }
            let byte = b.call(s.u8_zero, &[]);
            let value = b.call(s.u8_to_nat, &[byte]);
            s.exit(b, host, value)
        });
        for normalized in [false, true] {
            let mut source = source.clone();
            if normalized {
                // The second case becomes a match in which every arm exits.
                barb::test_support::normalize(&mut source);
            }
            lower_program(&source).unwrap();
        }
    }
}

#[test]
fn ignores_detached_arena_expressions() {
    let standard = Standard::new();
    let (exit, zero) = (standard.world.exit, standard.library.zero);
    let mut source = standard.main(|b, host, s| {
        let byte = b.call(s.u8_zero, &[]);
        let value = b.call(s.u8_to_nat, &[byte]);
        s.exit(b, host, value)
    });
    let nat = source.params(exit)[1];
    assert_eq!(source.ctor(zero).owner, nat);
    let zero = source.intern_number(nat, 0).unwrap();
    source.define(source.entry(), |b, args| {
        let zero = b.known(zero);
        b.call(exit, &[args[0], zero])
    });
    let machine = lower_program(&source).unwrap();
    assert_eq!(bodies(&machine), 1);
    assert_eq!(externals(&machine), 1);
}

/// A type that wraps a product is held as the product itself. Matching on the
/// wrapper binds the product without reading anything, and no cell is built.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture declares its types and functions and checks the lowering"
)]
fn matches_product_wrapper_transparently() {
    let mut standard = Standard::new();
    let nat = standard.library.nat;
    let p = &mut standard.library.program;
    let pair = p.declare_type("Pair");
    p.define_type(pair, &[constructor("MkPair", &[nat, nat])]);
    let boxed = p.declare_type("Boxed");
    p.define_type(boxed, &[constructor("MkBoxed", &[pair])]);
    let (mk_pair, mk_boxed) = (p.ctor_at(pair, 0), p.ctor_at(boxed, 0));
    let unbox = p.declare("unbox", &[boxed], pair);
    p.define(unbox, |b, args| {
        b.match_(args[0], boxed, |_, _, fields| fields[0])
    });
    let first = p.declare("first", &[pair], nat);
    p.define(first, |b, args| {
        b.match_(args[0], pair, |_, _, fields| fields[0])
    });
    let source = standard.main(|b, host, s| {
        let n = b.call(s.world.input, &[host]);
        let zero_value = b.con(s.library.zero, &[]);
        let inner = b.con(mk_pair, &[n, zero_value]);
        let boxed = b.con(mk_boxed, &[inner]);
        let inner = b.call(unbox, &[boxed]);
        let n = b.call(first, &[inner]);
        let two = s.nat(b, 2);
        let rest = b.call(s.library.modulo, &[n, two]);
        s.exit(b, host, rest)
    });
    let machine = lower_program(&source).unwrap();
    validate(&machine).unwrap();
    let rendered = machine.render();
    assert!(
        !machine
            .ops
            .iter()
            .any(|op| matches!(op, Op::Cell { .. } | Op::CellField { .. })),
        "{rendered}"
    );
    let unbox = machine
        .functions()
        .iter()
        .find(|function| machine.name(function.name) == "unbox")
        .expect("unbox is lowered");
    assert_eq!(
        machine.signature(unbox.params),
        machine.signature(unbox.returns.classes())
    );
    assert_eq!(machine.signature(unbox.params).len(), 2, "{rendered}");
}

/// A cell stores each field at the class that a projection reads it at. If a
/// value were stored at a narrower class, a projection could take a number for
/// an address.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture declares its types, builds its values, and checks facts and evaluation"
)]
fn preserves_cell_field_class_in_projection() {
    let mut standard = Standard::new();
    let (nat, zero) = (standard.library.nat, standard.library.zero);
    let p = &mut standard.library.program;
    // This type is recursive, so it is stored in cells.
    let pair = p.declare_type("Pair");
    p.define_type(
        pair,
        &[
            constructor("NoPair", &[]),
            constructor("MkPair", &[nat, nat, pair]),
        ],
    );
    let (no_pair, mk_pair) = (p.ctor_at(pair, 0), p.ctor_at(pair, 1));
    let first = p.declare("first", &[pair], nat);
    p.define(first, |b, args| {
        b.match_(args[0], pair, |b, ctor, fields| {
            if ctor == mk_pair {
                fields[0]
            } else {
                b.con(zero, &[])
            }
        })
    });
    let source = standard.main(|b, host, s| {
        let n = b.call(s.world.input, &[host]);
        let zero_value = b.con(s.library.zero, &[]);
        let rest = b.con(no_pair, &[]);
        let pair = b.con(mk_pair, &[n, zero_value, rest]);
        let n = b.call(first, &[pair]);
        let two = s.nat(b, 2);
        let rest = b.call(s.library.modulo, &[n, two]);
        s.exit(b, host, rest)
    });
    let machine = lower_program(&source).unwrap();
    validate(&machine).unwrap();
    let rendered = machine.render();
    let mut built = Vec::new();
    let mut read = Vec::new();
    for (op, results) in machine
        .functions()
        .iter()
        .filter_map(Function::body)
        .flat_map(|body| machine.walk_within(body))
    {
        match *op {
            Op::Cell { fields, .. } => built.extend(
                machine
                    .values(fields)
                    .iter()
                    .map(|&field| machine.class(field)),
            ),
            Op::CellField { index, .. } => read.push((index, machine.class(results[0]))),
            _ => {}
        }
    }
    // Each field is as wide as the values stored there. A read returns at most
    // 511, and the second field is always zero.
    assert_eq!(
        built,
        [
            Class::Bounded(barb::Bounds {
                low: 0,
                high: Some(511)
            }),
            Class::fixed(0),
            Class::Cell(CELLS)
        ],
        "{rendered}"
    );
    assert!(!read.is_empty(), "{rendered}");
    for (index, class) in read {
        assert_eq!(class, built[usize::try_from(index).unwrap()], "{rendered}");
    }
}
