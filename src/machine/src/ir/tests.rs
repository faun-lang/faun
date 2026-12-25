use super::*;
use crate::ir::test_support::{BUFFERS, CELLS};
use barb::constructor;
use barb::parameter;

/// The types and routines that a frontend declares for its host. `Host` gives a
/// program access to the routines, and `Never` has no values, because a routine
/// with that result doesn't return.
pub(super) struct World {
    pub host: barb::TypeId,
    pub never: barb::TypeId,
    pub exit: barb::FnId,
    pub input: barb::FnId,
}

/// Declares `exit!` and `read_byte!`. The routine called `read_byte!` tells
/// lowering how wide its result is.
pub(super) fn host(program: &mut barb::Program, nat: barb::TypeId) -> World {
    let host = program.declare_type("Host");
    program.define_type(host, &[constructor("Host", &[])]);
    let never = program.declare_type("Never");
    program.define_type(never, &[]);
    let exit = program.declare("exit!", &[host, nat], never);
    let input = program.declare("read_byte!", &[host], nat);
    World {
        host,
        never,
        exit,
        input,
    }
}

/// Defines `bounded!(host, test, n)`, which returns `n` if `test` is true and
/// otherwise exits with status 0. A program can use it to show that a count is
/// small before calculating with it.
pub(super) fn bounded(library: &mut barb::fixture::Library, world: &World) -> barb::FnId {
    let (nat, bool_, zero, yes) = (library.nat, library.bool_, library.zero, library.true_);
    let exit = world.exit;
    let program = &mut library.program;
    let bounded = program.declare_named(
        "bounded!",
        &[
            parameter("host", world.host),
            parameter("test", bool_),
            parameter("n", nat),
        ],
        nat,
    );
    program.define(bounded, |b, args| {
        b.match_(args[1], bool_, |b, ctor, _| {
            if ctor == yes {
                args[2]
            } else {
                let zero_value = b.con(zero, &[]);
                b.call(exit, &[args[0], zero_value])
            }
        })
    });
    bounded
}

/// Validates, optimizes and lowers a Barb program, as the default pipeline
/// does.
pub(super) fn machine(
    mut program: barb::Program,
    routines: &crate::platform::Routines,
) -> Result<Program, String> {
    barb::test_support::validate(&program)?;
    barb::test_support::schedule(&mut program);
    crate::lower_built_to_machine_ir(&program, routines)
}

/// A value may be narrower than its use, because the bits above its width are
/// zero. A wider value is an error. It has to be shortened with a `Convert`.
#[test]
fn rejects_value_wider_than_use() {
    let narrow = |bits| {
        let (mut program, main) = test_support::program("main");
        let accepts_value = program.declare("takes", &[Class::fixed(8)], &[]);
        program.define(accepts_value, |b, _| b.ret(&[]));
        program.define(main, |b, _| {
            let value = b.constant(Class::fixed(bits), 1);
            b.call(accepts_value, &[value]);
            let status = b.constant(Class::Word, 0);
            b.ret(&[status]);
        });
        program
    };

    assert!(validate(&narrow(8)).is_ok(), "the width it reads");
    assert!(validate(&narrow(3)).is_ok(), "narrower, which already fits");
    let error = validate(&narrow(16)).unwrap_err();
    assert!(error.contains("main calls `takes`"), "{error}");

    // The entry returns a word, and a byte is narrower than a word.
    let (mut program, main) = test_support::program("main");
    program.define(main, |b, _| {
        let byte = b.constant(Class::fixed(8), 250);
        b.ret(&[byte]);
    });
    assert!(validate(&program).is_ok());
}

/// A 33-bit number doesn't fit in a 32-bit word. It must be rejected in every
/// place that holds one word, and accepted if the word has 64 bits or the
/// number is converted to a word first.
#[test]
fn rejects_number_wider_than_word_held_in_one() {
    for (expected, shape) in wide_in_word() {
        let error = wide_in_word_at(32, shape, false).expect_err(expected);
        assert!(error.contains(expected), "{expected}: {error}");
        wide_in_word_at(32, shape, true)
            .unwrap_or_else(|error| panic!("{expected}, converted: {error}"));
        wide_in_word_at(64, shape, false)
            .unwrap_or_else(|error| panic!("{expected}, 64 bits: {error}"));
    }
}

type WideInWord = fn(&mut Builder, ValueId, FunctionId);

/// Each place that holds one word, with a part of the error message for it.
#[expect(clippy::too_many_lines, reason = "one table of shapes")]
fn wide_in_word() -> [(&'static str, WideInWord); 8] {
    [
        ("Return", |b, wide, _| b.ret(&[wide])),
        ("calls `takes`", |b, wide, takes| {
            b.call(takes, &[wide]);
            returned(b);
        }),
        ("stored as a leaf", |b, wide, _| {
            let shape = b.shape(&[Class::Word]);
            b.cell(CELLS, 0, shape, &[wide]);
            returned(b);
        }),
        ("Yield", |b, wide, _| {
            let yes = b.constant(Class::Word, 1);
            let word = b.constant(Class::Word, 2);
            let joined = b.if_(
                yes,
                &[Class::Word],
                |b| b.yield_(&[wide]),
                |b| b.yield_(&[word]),
            );
            b.ret(&joined);
        }),
        ("Continue", |b, wide, _| {
            let word = b.constant(Class::Word, 2);
            let stopped = b.loop_(&[word], &[Class::Word], |b, state| {
                let done = b.compare(Relation::Equal, state[0], state[0]);
                b.exit_if(done, |b| b.break_(&[state[0]]));
                b.continue_(&[wide]);
            });
            b.ret(&stopped);
        }),
        ("a buffer length must fit a word", |b, wide, _| {
            let shape = b.shape(&[Class::Word]);
            b.buffer_room(BUFFERS, wide, shape);
            returned(b);
        }),
        ("invalid stored class", |b, wide, _| {
            let data = b.data(&[0; 8]);
            let data = b.address_of(data);
            b.store(Width::Word, data, Offset::Words(0), wide);
            returned(b);
        }),
        ("read as Word", |b, wide, _| {
            let word = b.constant(Class::Word, 2);
            let sum = b.binary_at(Class::Word, Binary::Add, word, wide);
            b.ret(&[sum]);
        }),
    ]
}

/// Validates a program that uses a 33-bit number in the place `shape`, on a
/// machine with words of `word_bits`.
fn wide_in_word_at(word_bits: u16, shape: WideInWord, converted: bool) -> Result<(), String> {
    let (mut program, main) = test_support::program("main");
    program
        .bind_word(WordWidth::new(word_bits))
        .expect("a word the program allows");
    let takes = program.declare("takes", &[Class::Word], &[]);
    program.define(takes, |b, _| b.ret(&[]));
    program.define(main, |b, _| {
        let wide = b.constant(Class::fixed(33), 1 << 32);
        let wide = if converted {
            b.convert(Class::Word, wide)
        } else {
            wide
        };
        shape(b, wide, takes);
    });
    validate(&program)
}

fn returned(b: &mut Builder) {
    let status = b.constant(Class::Word, 0);
    b.ret(&[status]);
}

/// A machine may take a shift's distance modulo the width of the value. No
/// instruction can then shift by that width or more.
#[test]
fn rejects_shift_past_words_holding_value() {
    let shift_byte = |word_bits, by| {
        let (mut program, main) = test_support::program("main");
        program
            .bind_layout(Layout { word_bits })
            .expect("a layout the program allows");
        program.define(main, |b, _| {
            let byte = b.constant(Class::fixed(8), 200);
            let moved = b.shift(Class::fixed(8), Direction::Down, byte, by);
            b.ret(&[moved]);
        });
        validate(&program)
    };

    for word_bits in [16, 32] {
        assert!(shift_byte(word_bits, word_bits - 1).is_ok());
        for by in [word_bits, word_bits + 1, 2 * word_bits] {
            let error = shift_byte(word_bits, by).unwrap_err();
            assert!(error.contains("must move fewer places"), "{error}");
        }
    }
}

/// The operands are read at the width of the result. A narrower one is fine,
/// but the upper bits of a wider one would be lost without a warning.
#[test]
fn rejects_operand_wider_than_instruction() {
    let try_copy = |left: Class, right: Class| {
        let (mut program, main) = test_support::program("main");
        program.define(main, |b, _| {
            let left = b.constant(left, 1);
            let right = b.constant(right, 1);
            // The result has the class of the left operand.
            let sum = b.binary(Binary::Add, left, right);
            let sum = b.convert(Class::Word, sum);
            b.ret(&[sum]);
        });
        validate(&program)
    };

    let byte = Class::fixed(8);
    assert!(try_copy(Class::Word, byte).is_ok(), "a byte read as a word");
    assert!(try_copy(byte, byte).is_ok());
    let error = try_copy(byte, Class::Word).unwrap_err();
    assert!(error.contains("read as"), "{error}");
}

#[test]
fn bounds_instruction_size() {
    assert!(size_of::<Op>() <= 24, "{} bytes", size_of::<Op>());
}

/// A call matches its arguments by position. No later tier checks their number
/// or classes, so a mistake would be compiled without an error.
#[test]
fn validates_internal_call_arity_and_classes() {
    let bad = |args: usize, class: Class| {
        let (mut program, main) = test_support::program("main");
        let identity = program.declare("takes_one", &[Class::Word], &[Class::Word]);
        program.define(identity, |b, params| b.ret(&[params[0]]));
        program.define(main, |b, _| {
            let arguments: Vec<_> = (0..args).map(|_| b.constant(class, 1)).collect();
            let results = b.call(identity, &arguments);
            b.ret(&results);
        });
        validate(&program)
    };

    assert!(bad(1, Class::Word).is_ok());
    let error = bad(2, Class::Word).unwrap_err();
    assert!(error.contains("main calls `takes_one`"), "{error}");
    // A byte can be used as a word, but an address is not a number, even at the
    // same width.
    assert!(bad(1, Class::fixed(8)).is_ok());
    let error = bad(1, Class::Address).unwrap_err();
    assert!(error.contains("main calls `takes_one`"), "{error}");
}

/// A target's routine is checked in the same way. Its signature is the only
/// description of what it reads.
#[test]
fn validates_platform_call_contract() {
    let (mut program, main) = test_support::program("main");
    let exit = crate::platform::Routines::builtin().declare(&mut program, "exit!");
    program.define(main, |b, _| {
        b.call(exit, &[]);
        let status = b.constant(Class::Word, 0);
        b.ret(&[status]);
    });

    let error = validate(&program).unwrap_err();
    assert!(error.contains("main calls `exit!`"), "{error}");
}

/// A routine that doesn't return must be the last instruction of its region.
#[test]
fn rejects_instructions_after_terminal_routine() {
    let (mut program, main) = test_support::program("main");
    let exit = crate::platform::Routines::builtin().declare(&mut program, "exit!");
    program.define(main, |b, _| {
        let status = b.constant(Class::Word, 0);
        b.call(exit, &[status]);
        let value = b.constant(Class::Word, 1);
        b.ret(&[value]);
    });

    let error = validate(&program).unwrap_err();
    assert!(error.contains("does not come back"), "{error}");

    let (mut program, main) = test_support::program("main");
    let exit = crate::platform::Routines::builtin().declare(&mut program, "exit!");
    program.define(main, |b, _| {
        let status = b.constant(Class::Word, 0);
        b.call(exit, &[status]);
    });
    assert!(validate(&program).is_ok());
}

/// A program may declare one routine several times, with different names and
/// types. The declarations have no bodies, so nothing is compiled twice.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one program declared, its routine written down, and what is lowered read back"
)]
fn resolves_multiple_declarations_to_same_provider() {
    let mut program = barb::Program::default();
    let nat = program.declare_type("Nat");
    program.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let bool_ = program.declare_type("Bool");
    program.define_type(
        bool_,
        &[constructor("False", &[]), constructor("True", &[])],
    );

    let declare_provider = |program: &mut barb::Program, name, type_| {
        let id = program.declare(name, &[type_], type_);
        program.set_external_symbol(id, "hold");
        id
    };
    let natural_provider = declare_provider(&mut program, "held_nat", nat);
    let bool_provider = declare_provider(&mut program, "held_bool", bool_);

    let (yes, zero) = (program.ctor_at(bool_, 1), program.ctor_at(nat, 0));
    let main = program.declare("main", &[], nat);
    program.define(main, |b, _| {
        let true_ = b.con(yes, &[]);
        let condition = b.call(bool_provider, &[true_]);
        let zero_value = b.con(zero, &[]);
        let result = b.call(natural_provider, &[zero_value]);
        b.match_(condition, bool_, |_, _, _| result)
    });
    program.set_entry(main);

    let mut routines = crate::platform::Routines::builtin();
    routines.push(crate::platform::Routine {
        name: "hold".to_owned(),
        parameters: vec![crate::platform::Parameter::Scalar(Class::Word)],
        returns: crate::platform::Returns::Value(Class::Word),
    });

    let machine = lower_built(&program, &routines).expect("a representable program");
    let providers: Vec<&str> = machine
        .functions()
        .iter()
        .filter(|f| f.definition == Definition::External)
        .map(|f| machine.name(f.name))
        .collect();
    // The names in the source are replaced by the routine's name. The
    // parameters share the third symbol, which is only used in diagnostics.
    assert_eq!(providers, ["hold", "hold"], "both answered elsewhere");
    assert_eq!(machine.symbols.len(), 3, "main, hold, and v0 only");
}

/// A routine's argument is only accepted if its value is known to fit the width
/// that the routine reads. A wider value is an error, because shortening it
/// would change it without a warning.
#[test]
fn rejects_external_argument_outside_signature_width() {
    let mut routines = crate::platform::Routines::builtin();
    routines.push(crate::platform::Routine {
        name: "narrow".to_owned(),
        parameters: vec![crate::platform::Parameter::Scalar(Class::fixed(4))],
        returns: crate::platform::Returns::Unit,
    });

    let try_lower = |value: u64| {
        let mut program = barb::Program::default();
        let nat = program.declare_type("Nat");
        program.define_type(
            nat,
            &[constructor("Zero", &[]), constructor("Succ", &[nat])],
        );
        let unit = program.declare_type("Unit");
        program.define_type(unit, &[constructor("Only", &[])]);

        let narrow = program.declare("narrow", &[nat], unit);
        program.set_external_symbol(narrow, "narrow");

        let number = program.intern_number(nat, value).unwrap();
        let main = program.declare("main", &[], nat);
        program.define(main, |b, _| {
            let value = b.known(number);
            b.call(narrow, &[value]);
            value
        });
        program.set_entry(main);

        lower_built(&program, &routines)
    };

    try_lower(9).expect("a value inside four bits");

    let error = try_lower(100).unwrap_err();
    assert!(error.contains("`narrow`"), "{error}");
}

/// `Some(n)` is passed as two values: its tag, and a payload as wide as the
/// result of `read_byte!`.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture declares its types and host, builds the program, and checks its signature"
)]
fn retains_constructor_payload() {
    let routines = crate::platform::Routines::builtin();
    let mut source = barb::Program::default();
    let nat = source.declare_type("Nat");
    source.define_type(
        nat,
        &[constructor("Zero", &[]), constructor("Succ", &[nat])],
    );
    let maybe = source.declare_type("Maybe");
    source.define_type(
        maybe,
        &[constructor("None", &[]), constructor("Some", &[nat])],
    );
    let (zero, some) = (source.ctor_at(nat, 0), source.ctor_at(maybe, 1));
    let world = host(&mut source, nat);
    let unwrap = source.declare("unwrap", &[maybe], nat);
    source.define(unwrap, |b, args| {
        b.match_(args[0], maybe, |b, ctor, fields| {
            if ctor == some {
                fields[0]
            } else {
                b.con(zero, &[])
            }
        })
    });
    let main = source.declare_named("main!", &[parameter("host", world.host)], world.never);
    source.define(main, |b, args| {
        let n = b.call(world.input, &[args[0]]);
        let optional = b.con(some, &[n]);
        b.call(unwrap, &[optional]);
        let status = b.con(zero, &[]);
        b.call(world.exit, &[args[0], status])
    });
    source.set_entry(main);
    let program = lower_built(&source, &routines).unwrap();
    let unwrap = program
        .functions()
        .iter()
        .find(|function| program.name(function.name) == "unwrap")
        .unwrap();
    assert_eq!(
        program.signature(unwrap.params),
        [
            Class::fixed(1),
            Class::Bounded(barb::Bounds {
                low: 0,
                high: Some(511)
            })
        ],
        "{}",
        program.render()
    );
    assert!(!program.ops.iter().any(|op| matches!(op, Op::Cell { .. })));
}

/// A type with a single constructor and no fields needs no bits, so its value
/// isn't passed. `exit!` is then missing its status.
#[test]
fn rejects_host_call_missing_arguments() {
    let routines = crate::platform::Routines::builtin();
    let mut source = barb::Program::default();
    let nat = source.declare_type("Nat");
    source.define_type(nat, &[constructor("Zero", &[])]);
    let zero = source.ctor_at(nat, 0);
    let world = host(&mut source, nat);
    let main = source.declare_named("main!", &[parameter("host", world.host)], world.never);
    source.define(main, |b, args| {
        let status = b.con(zero, &[]);
        b.call(world.exit, &[args[0], status])
    });
    source.set_entry(main);
    let error = machine(source, &routines).unwrap_err();
    assert!(
        error.contains("`exit!` requires a word, but receives nothing"),
        "{error}"
    );
}

/// A number is as wide as its greatest possible value needs, which Barb
/// calculates. A number without a known bound is held in a machine word.
#[test]
fn chooses_scalar_width_from_value_bounds() {
    let routines = crate::platform::Routines::builtin();
    let mut library = barb::fixture::Library::new();
    let two = library.number(2);
    let (nat, add) = (library.nat, library.add);
    let world = host(&mut library.program, nat);
    let main =
        library
            .program
            .declare_named("main!", &[parameter("host", world.host)], world.never);
    library.program.define(main, |b, args| {
        let two = b.known(two);
        let four = b.call(add, &[two, two]);
        b.call(world.exit, &[args[0], four])
    });
    library.program.set_entry(main);
    let program = machine(library.program, &routines).expect("a program");
    let classes: Vec<_> = (0..program.values_count())
        .map(|at| program.class(ValueId::at(at)))
        .collect();

    // 2 + 2 is 4, which needs three bits.
    assert!(
        classes.iter().any(|class| class.width() == Some(3)),
        "{classes:?}"
    );
    assert!(
        classes
            .iter()
            .all(|class| class.width().is_some_and(|bits| bits <= 3) || *class == Class::Word),
        "{classes:?}"
    );
}
