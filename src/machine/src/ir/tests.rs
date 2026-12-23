use super::*;
use crate::ir::test_support::{BUFFERS, CELLS};
use barb::constructor;
use barb::parameter;

/// What a frontend declares for its host: the authority a program is
/// passed, a type with no values for what never comes back, and the
/// routines, each bodyless and named for what answers it.
pub(super) struct World {
    pub host: barb::TypeId,
    pub never: barb::TypeId,
    pub exit: barb::FnId,
    pub input: barb::FnId,
}

/// Declare `exit!` and `read_byte!` over `nat`. The byte read is the
/// program's input from outside; how wide it is, lowering assumes from the
/// routine it names.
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

/// `bounded!(host, test, n)`: `n` where `test` is true, and leaving with
/// zero where it is false. A program writes this to prove a count small
/// before it does arithmetic on it.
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

/// Validate and optimize a Barb program as the default pipeline does, then
/// lower it.
pub(super) fn machine(
    mut program: barb::Program,
    routines: &crate::platform::Routines,
) -> Result<Program, String> {
    barb::test_support::validate(&program)?;
    barb::test_support::schedule(&mut program);
    crate::lower_built_to_machine_ir(&program, routines)
}

/// A width is what a value needs, so a value needing fewer bits than what
/// reads it is already what reads it: what it holds above those bits is
/// zero. Needing more is the mistake, and `Convert` is what says where a
/// value is taken modulo a width rather than assumed to fit one.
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

    // The entry leaves with a word, and a byte is a word with nothing above
    // its eight bits.
    let (mut program, main) = test_support::program("main");
    program.define(main, |b, _| {
        let byte = b.constant(Class::fixed(8), 250);
        b.ret(&[byte]);
    });
    assert!(validate(&program).is_ok());
}

/// A number wider than the target's word reaches each place that holds one
/// word: a result, an argument, a leaf, a branch's result, a loop's state, a
/// length, a stored value and a word's operand. Each is rejected on a
/// 32-bit word, and each is right where the number is converted to a word
/// first, which says the bits above it go, or where the word is 64 bits.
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

/// Each place that holds one word, given a number, and what rejects it.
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

/// `shape` given a 33-bit number, in a program lowered for `word_bits`.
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

/// A machine may take a shift's distance modulo the width of what it
/// shifts, so a distance of that width or more has no instruction.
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

/// Operands are read at the width of what they answer, and a value needing
/// fewer bits already reads as one needing more. Wider than what reads it is
/// the mistake: the bits above would be dropped without anything saying so.
#[test]
fn rejects_operand_wider_than_instruction() {
    let try_copy = |left: Class, right: Class| {
        let (mut program, main) = test_support::program("main");
        program.define(main, |b, _| {
            let left = b.constant(left, 1);
            let right = b.constant(right, 1);
            // The result is as wide as the left operand, which is what a
            // program building its own IR means by adding them.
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

/// A call reads its arguments by position, so one too many or one of the
/// wrong class is read as something it is not. Nothing below this tier
/// checks, and a target would compile it in silence.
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
    // A byte is read as a word without anything in between; an address is
    // not a number, whatever it is as wide as.
    assert!(bad(1, Class::fixed(8)).is_ok());
    let error = bad(1, Class::Address).unwrap_err();
    assert!(error.contains("main calls `takes_one`"), "{error}");
}

/// The same of a routine a target answers for, whose signature is the only
/// thing saying what it reads.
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

/// A routine that does not come back is the end of its region. A program
/// that carries on after one is saying something no target can lay out,
/// and the mistake is in the saying rather than in any of the three.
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

/// One routine, reached by two names. What a program calls a thing and what
/// answers for it are different names, so a program may declare the same
/// routine at as many types as it uses it at -- there is no body to copy, so
/// nothing is duplicated by saying it twice.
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
    // Lowering resolves source aliases; machine declarations retain only the
    // provider name. Parameter names are shared diagnostic symbols.
    assert_eq!(providers, ["hold", "hold"], "both answered elsewhere");
    assert_eq!(machine.symbols.len(), 3, "main, hold, and v0 only");
}

/// A value too wide for what a routine reads is rejected, not narrowed.
///
/// Where a width was evaluated from the same bounds the value was, holding
/// a value in fewer bits takes nothing off it. A routine's width came from
/// outside and says nothing about what a program evaluated, so a value not
/// fitting one is a program this tier cannot lower rather than a value to
/// quietly make fit.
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

/// A payload-carrying constructor is its tag and its payload, not merely
/// its tag: a sum of numbers is a tagged union, whose slot is as wide as
/// what the routine read answers.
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
            Class::Bounded(barb::Bounds::at(1)),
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

/// What a routine reads is what the name means, not what a program hands
/// it. A type with one constructor says nothing by being one value rather
/// than another, so it carries no bits and is not passed at all -- which
/// leaves `exit!` with no status to leave with.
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

/// How wide a number is held is what its values can be, evaluated by the
/// tier above from what the program does with them. Nothing says it and
/// nothing wraps: a value needing three bits is held in three bits, and a
/// value nothing bounds is held in a machine word.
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

    // Two and two is four, which three bits hold.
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
