//! Tests that a value is built where it ends up: a record returned as its
//! fields, an element stored once in its list, a list returned without a
//! copy, and nothing built only to be destructured.
//!
//! A case is one test. Most measure what 100 more steps of a small program
//! cost, through `StepCost`; the rest read a function of `faun emit target`.
//! A test named `gap_` checks a behaviour the compiler lacks, through
//! `assert_gap`.

use crate::support;
use crate::support::assert_gap;
use crate::support::emitted::{Emitted, Pattern, Stage, bounded};
use crate::support::step_cost::{STEPS, StepCost};
use faun_machine::ir::Class;

const INTERPOLATION: &str = r#"
    main!(host) -> (
      args = host.args!()
      a = Str.from_utf8(args.get(1).ok_or([])).ok_or("")
      args = host.args!()
      b = Str.from_utf8(args.get(2).ok_or([])).ok_or("")
      host.println!("[${a} and ${b}]")
      host.exit!(0)
    )
    "#;

const DECIMAL: &str = r#"
    main!(host) -> (
      args = host.args!()
      input = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
      n = input % 1000
      m = n + 1001
      piece = n.inspect()
      host.print!("[${piece} kg; ${m} units]")
      host.exit!(0)
    )
    "#;

const SINGLETON: &str = "
    main!(host) -> (
      args = host.args!()
      bytes = args.get(1).ok_or([])
      byte = U8.wrap(bytes.len() + 48)
      piece = [byte]
      host.stdout.write_all!(bytes.concat(piece))
      host.exit!(0)
    )
    ";

#[test]
fn prepending_to_a_counted_byte_builder_uses_one_buffer() {
    let cost = StepCost::of(
        "
        app : {stdin: List(U8), *} -> Str
        app(input) -> input.stdin.fold(0, |sum, byte| (
          suffix = List.range(5).map(|i| U8.wrap(i + sum))
          bytes = [byte, 'a', 'b', *suffix]
          (sum + bytes.get(sum % 8).ok_or(0).to_nat() + 1) % 1009
        )).inspect()
        ",
    );
    assert_eq!(cost.printed(), "253");
    assert_eq!(cost.allocations(), STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("seq.reserve"), 0, "{cost:?}");
}

#[test]
fn prepends_spend_reserved_slots_only_on_a_private_suffix() {
    let source = r#"
        main!(host) -> (
          args = host.args!()
          n = args.len()
          digits = List.range(5).map(|i| '0' + U8.wrap((i + n) % 10))
          code = ['a', 'b', *digits]
          host.println!(Str.from_ascii(code).ok_or(""))
          host.exit!(0)
        )
    "#;
    let shared = source.replace(
        "host.exit!",
        r#"host.println!(Str.from_ascii(['z', *digits]).ok_or(""))
          host.exit!"#,
    );
    let reserve = Pattern::CallPrefix("seq.reserve.");
    for (text, expected) in [
        (source, "ab12345\n"),
        (shared.as_str(), "ab12345\nz12345\n"),
    ] {
        let emitted = Emitted::of(Stage::Target, text);
        assert_eq!(
            emitted.function("main!").count(reserve) == 0,
            text == source
        );
        let package = support::Package::new("prepend", text);
        let run = support::run_file(&package.entry(), &[]);
        assert_eq!(run.status, 0);
        assert_eq!(run.written, expected);
    }
}

#[test]
fn short_interpolation_can_wrap_a_counted_builder_in_its_own_buffer() {
    let source = r#"
        main!(host) -> (
          args = host.args!()
          n = args.len()
          digits = List.range(5).map(|i| '0' + U8.wrap((i + n) % 10))
          code = Str.from_ascii(digits).ok_or("")
          host.println!("[${code}] sample!")
          host.exit!(0)
        )
    "#;
    let prefixed = source.replace("ascii(digits)", "ascii(['a', 'b', *digits])");
    for (text, expected) in [
        (source, "[12345] sample!\n"),
        (prefixed.as_str(), "[ab12345] sample!\n"),
    ] {
        let emitted = Emitted::of(Stage::Target, text);
        assert_eq!(emitted.function("main!").calls("seq.small"), 1);
        let package = support::Package::new("wrapped", text);
        let run = support::run_file(&package.entry(), &[]);
        assert_eq!(run.status, 0);
        assert_eq!(run.written, expected);
    }
}

#[test]
fn a_byte_joined_to_the_end_is_appended_without_a_temporary() {
    let emitted = Emitted::of(Stage::Claims, SINGLETON);
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::BufferAppend), 3);
    assert_eq!(main.count(Pattern::BufferPush), 0);
    assert_eq!(main.count(Pattern::BufferExtend), 0);
}

#[test]
fn short_pieces_append_their_elements_in_order() {
    for piece in [
        "[byte, byte]",
        "[' ', byte, ' ']",
        "[byte, byte, byte, byte]",
    ] {
        let source = SINGLETON.replace("[byte]", piece);
        let emitted = Emitted::of(Stage::Claims, &source);
        let main = emitted.function("main!");
        assert_eq!(main.count(Pattern::BufferPush), 0, "{piece}");
        assert_eq!(main.count(Pattern::BufferExtend), 0, "{piece}");
    }
}

#[test]
fn short_pieces_stay_materialized_across_effects_and_other_readers() {
    for effect in ["host.print!(\"begin\")", "host.stdout.write_all!(piece)"] {
        let source = SINGLETON.replace("[byte]", &format!("[' ', byte, ' ']\n      {effect}"));
        let emitted = Emitted::of(Stage::Claims, &source);
        assert!(emitted.function("main!").count(Pattern::BufferExtend) > 0);
    }
}

#[test]
fn a_byte_piece_with_another_reader_stays_materialized() {
    let source = SINGLETON.replace(
        "piece = [byte]",
        "piece = [byte]\n      host.stdout.write_all!(piece)",
    );
    let emitted = Emitted::of(Stage::Claims, &source);
    assert!(emitted.function("main!").count(Pattern::BufferExtend) > 0);
}

#[test]
fn a_byte_piece_built_before_an_effect_stays_materialized() {
    let source = SINGLETON.replace(
        "piece = [byte]",
        "piece = [byte]\n      host.print!(\"begin\")",
    );
    let emitted = Emitted::of(Stage::Claims, &source);
    assert!(emitted.function("main!").count(Pattern::BufferExtend) > 0);
}

const MAPPED_BYTE: &str = "
    to_byte : U8 -> List(U8)
    to_byte(byte) -> [U8.wrap(byte.to_nat() + 1)]
    main!(host) -> (
      args = host.args!()
      input = args.get(1).ok_or([])
      output = input.map(to_byte).join([','])
      host.stdout.write_all!(output)
      host.exit!(0)
    )
    ";

#[test]
fn a_mapped_byte_piece_is_borrowed_even_on_the_first_iteration() {
    let emitted = Emitted::of(Stage::Claims, MAPPED_BYTE);
    let main = emitted.function("main!");
    // Only argv construction still pushes. The first piece borrows the
    // byte table and later iterations extend by the separator and one byte.
    assert_eq!(main.count(Pattern::BufferAppend), 2);
    assert_eq!(main.count(Pattern::BufferExtend), 2);
}

#[test]
fn a_mapped_piece_of_unproven_length_stays_materialized() {
    let source = MAPPED_BYTE.replace(
        "[U8.wrap(byte.to_nat() + 1)]",
        "if byte == 0 then [] else [U8.wrap(byte.to_nat() + 1), byte]",
    );
    let emitted = Emitted::of(Stage::Claims, &source);
    assert_eq!(emitted.function("main!").count(Pattern::BufferExtend), 2);
}

const MAPPED_SLICES: &str = r#"
    main!(host) -> (
      bytes = host.stdin.read_to_end!()
      input = bytes.ok_or([])
      output = input.map(|byte| input.drop(byte.to_nat()).concat("!".to_utf8())).join([])
      host.stdout.write_all!(output)
      host.exit!(0)
    )
    "#;

#[test]
fn a_join_appends_both_slices_after_the_first_piece() {
    let code = Emitted::of(Stage::Claims, MAPPED_SLICES);
    // One extension in the first arm, two straight into the accumulator in the other.
    assert_eq!(code.function("main!").count(Pattern::BufferExtend), 3);
    let program = support::Package::new("slices", MAPPED_SLICES);
    let compiled = program.compile();
    for bytes in [b"".as_slice(), b"a", b"\x01ab", b"\x02\x00cd"] {
        let expected = bytes
            .iter()
            .flat_map(|&n| bytes.iter().skip(usize::from(n)).copied().chain(*b"!"))
            .collect::<Vec<_>>();
        let run = compiled.run(bytes);
        assert_eq!(run.status, 0);
        assert_eq!(run.written.as_bytes(), expected);
    }
}

#[test]
fn a_join_reserves_for_the_slice_and_its_separator_together() {
    for source in [
        MAPPED_SLICES.replace(r#""!""#, r#""::""#),
        MAPPED_SLICES.replace(
            r#".concat("!".to_utf8())).join([])"#,
            r#").join("::".to_utf8())"#,
        ),
    ] {
        let emitted = Emitted::of(Stage::Target, &source);
        // At most the initial piece needs the general join helper.
        let main = emitted.function("main!");
        let join = Pattern::CallPrefix("seq.join.");
        assert!(main.count(join) <= 1);
        let narrow = Emitted::of_target(Stage::Target, "wasm32-wasi", &source);
        assert!(narrow.function("main!").count(join) >= 2);
        let program = support::Package::new("separator", &source);
        let run = program.compile().run(b"\x02\x04ab");
        assert_eq!(run.status, 0);
        let expected = if source.contains(".concat(") {
            "ab::::::::"
        } else {
            "ab::::::"
        };
        assert_eq!(run.written, expected);
    }
}

#[test]
fn a_join_keeps_a_shortened_piece() {
    let source = MAPPED_SLICES.replace(")).join", ").take(2)).join");
    let code = Emitted::of(Stage::Claims, &source);
    assert_eq!(code.function("main!").count(Pattern::BufferExtend), 2);
}

const APPEND_DECIMAL: &str = r"
        main!(host) -> (
          read = host.stdin.read_to_end!()
          bytes = read.ok_or([])
          n = Nat.from_utf8(bytes).ok_or(0) % 100000
          digits = n.inspect().to_utf8()
          joined = bytes.concat(digits)
          host.stdout.write_all!(joined) is Ok(_) else return host.exit!(1)
          host.println!(bytes.len().inspect())
          host.exit!(0)
        )
    ";

#[test]
fn appends_both_widths_of_a_short_decimal() {
    let source = APPEND_DECIMAL
        .replace("100000", "100")
        .replace("println!", "print!");
    let emitted = Emitted::of(Stage::Target, &source);
    let main = emitted.function("main!");
    assert_eq!(main.count(Pattern::CallPrefix("seq.join.")), 0);
    let package = support::Package::new("short-decimal-append", &source);
    let program = package.compile();
    for n in 0..100 {
        let text = n.to_string();
        let ran = program.run(text.as_bytes());
        assert_eq!(ran.status, 0);
        assert_eq!(ran.written, format!("{text}{text}{}", text.len()));
    }
}

#[test]
fn appends_only_a_whole_decimal_directly() {
    let source = APPEND_DECIMAL;
    let emitted = Emitted::of(Stage::Target, source);
    assert_eq!(emitted.function("main!").calls("seq.decimal_length"), 1);
    let prefix = source.replace("concat(digits)", "concat(digits.take(1))");
    let shortened = Emitted::of(Stage::Target, &prefix);
    assert_eq!(shortened.function("main!").calls("seq.decimal_length"), 0);
    let package = support::Package::new("appended-decimals", source);
    let program = package.compile();
    for n in [0, 9, 10, 99, 100, 999, 1000, 9999, 10000, 99999, 100_000] {
        let text = n.to_string();
        let ran = program.run(text.as_bytes());
        assert_eq!(ran.status, 0);
        assert_eq!(
            ran.written,
            format!("{text}{}{}\n", n % 100_000, text.len())
        );
    }
}

#[test]
fn bounded_decimals_are_written_in_the_join() {
    let emitted = Emitted::of(Stage::Target, DECIMAL);
    let main = emitted.function("main!");
    assert_eq!(main.calls("seq.decimal_length"), 1);
    assert_eq!(main.calls("nat_decimal_onto"), 0);
    assert_eq!(main.calls("seq.concat_bytes"), 1);
}

#[test]
fn short_pieces_and_a_single_digit_need_no_descriptor_table() {
    let source = DECIMAL.replace("input % 1000", "input % 10").replace(
        "input = Nat.from_utf8(args.get(1)",
        "read = host.stdin.read_to_end!()\n      input = Nat.from_utf8(read",
    );
    let emitted = Emitted::of(Stage::Target, &source);
    let main = emitted.function("main!");
    assert_eq!(main.calls("seq.decimal_length"), 0);
    assert_eq!(main.calls("nat_decimal_onto"), 0);
    assert_eq!(main.calls("seq.concat_bytes"), 0);
    let package = support::Package::new("fixed-pieces", &source);
    let program = package.compile();
    for n in 0..10 {
        let ran = program.run(n.to_string().as_bytes());
        assert_eq!(ran.status, 0);
        assert_eq!(ran.written, format!("[{n} kg; {} units]", n + 1001));
    }
}

#[test]
fn small_decimals_can_share_and_slice_their_digits() {
    let source = r#"
        main!(host) -> (
          read = host.stdin.read_to_end!()
          n = Nat.from_utf8(read.ok_or([])).ok_or(0) % 100
          digits = n.inspect()
          host.print!(digits)
          host.print!(Str.from_utf8(digits.to_utf8().take(1)).ok_or(""))
          host.exit!(0)
        )
    "#;
    for target in ["wasm32-wasi", "x86_64-linux"] {
        let emitted = Emitted::of_target(Stage::Target, target, source);
        let main = emitted.function("main!");
        assert_eq!(main.calls("nat_decimal_onto"), 0);
        assert_eq!(main.count(Pattern::CallPrefix("seq.reserve.")), 0);
    }
    let package = support::Package::new("small-decimals", source);
    let program = package.compile();
    for n in 0..100 {
        let text = n.to_string();
        let ran = program.run(text.as_bytes());
        assert_eq!(ran.status, 0);
        assert_eq!(ran.written, format!("{text}{}", &text[..1]));
    }
}

#[test]
fn a_prefix_shorter_than_the_decimal_keeps_its_formatter() {
    let source = DECIMAL.replace("input % 1000", "100 + input % 10").replace(
        "piece = n.inspect()",
        "piece = Str.from_utf8(n.inspect().to_utf8().take(1)).ok_or(\"\")",
    );
    let emitted = Emitted::of(Stage::Target, &source);
    assert!(emitted.function("main!").calls("nat_decimal_onto") > 0);
}

#[test]
fn decimal_joins_on_the_6502_keep_their_existing_formatter() {
    let emitted = Emitted::of_target(Stage::Claims, "mos6502-sim65", DECIMAL);
    let main = emitted.function("main!");
    assert!(main.calls("nat_decimal_onto") > 0);
    assert!(main.calls("List.all") > 0);
}

#[test]
fn unbounded_decimal_selects_its_writer_at_runtime() {
    let source = r#"
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          host.print!("[${n} units]")
          host.exit!(0)
        )
    "#;
    let emitted = Emitted::of(Stage::Target, source);
    let main = emitted.function("main!");
    assert_eq!(main.calls("seq.decimal_length"), 1);
    assert_eq!(main.calls("nat_decimal_onto"), 1);
    assert_eq!(main.calls("seq.concat_bytes"), 1);
    assert_eq!(main.count(Pattern::CallWith("nat.from_word", 1 << 63)), 0);
}

#[test]
fn printing_one_number_keeps_the_single_formatter_loop() {
    let source = r#"
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          host.println!("${n}")
          host.exit!(0)
        )
    "#;
    let emitted = Emitted::of(Stage::Target, source);
    assert!(!emitted.has("nat_decimal_onto"));
    assert!(!emitted.has("seq.decimal_length"));
}

#[test]
fn repeating_an_unbounded_decimal_keeps_its_formatter() {
    let source = r#"
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(0)
          host.print!("[${n} by ${n}]")
          host.exit!(0)
        )
    "#;
    let emitted = Emitted::of(Stage::Target, source);
    let main = emitted.function("main!");
    assert!(main.calls("nat_decimal_onto") > 0);
    assert_eq!(main.calls("seq.decimal_length"), 0);
}

const SIGNED_DECIMAL: &str = r#"
    main!(host) -> (
      args = host.args!()
      n = Int.from_utf8(args.get(1).ok_or([])).ok_or(0)
      piece = n.inspect()
      host.print!("[${piece} units]")
      host.exit!(0)
    )
"#;

#[test]
fn a_signed_decimal_is_written_in_the_join() {
    let emitted = Emitted::of(Stage::Target, SIGNED_DECIMAL);
    let main = emitted.function("main!");
    assert_eq!(main.calls("seq.decimal_length"), 1);
    assert_eq!(main.calls("nat_decimal_onto"), 1);
    assert_eq!(main.calls("seq.concat_bytes"), 1);
}

#[test]
fn a_signed_decimal_with_a_second_reader_is_materialized() {
    let source = SIGNED_DECIMAL.replace(
        "piece = n.inspect()",
        "piece = n.inspect()\n      host.print!(piece)",
    );
    let emitted = Emitted::of(Stage::Target, &source);
    assert_eq!(emitted.function("main!").calls("seq.decimal_length"), 0);
}

#[test]
fn destination_decimals_write_zero_and_cross_the_word_boundary() {
    let source = SIGNED_DECIMAL.replace(
        "n = Int.from_utf8(args.get(1).ok_or([])).ok_or(0)",
        "read = host.stdin.read_to_end!()\n      n = Int.from_utf8(read.ok_or([])).ok_or(0)",
    );
    let package = support::Package::new("destination-decimals", &source);
    let program = package.compile();
    for text in [
        "0",
        "9",
        "10",
        "-10",
        "9223372036854775807",
        "-9223372036854775808",
    ] {
        let ran = program.run(text.as_bytes());
        assert_eq!(ran.status, 0);
        assert_eq!(ran.written, format!("[{text} units]"));
    }
}

#[test]
fn decimal_pieces_with_another_reader_stay_materialized() {
    let source = DECIMAL.replace(
        "piece = n.inspect()",
        "piece = n.inspect()\n      host.print!(piece)",
    );
    let emitted = Emitted::of(Stage::Target, &source);
    assert!(emitted.function("main!").calls("nat_decimal_onto") > 0);
}

#[test]
fn decimal_pieces_built_before_an_effect_stay_materialized() {
    let source = DECIMAL.replace(
        "piece = n.inspect()",
        "piece = n.inspect()\n      host.print!(\"begin\")",
    );
    let emitted = Emitted::of(Stage::Target, &source);
    assert!(emitted.function("main!").calls("nat_decimal_onto") > 0);
}

#[test]
fn a_digit_buffer_with_unproved_bytes_keeps_the_ascii_test() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          bytes = args.get(1).ok_or([])
          n = Nat.from_utf8(bytes).ok_or(0)
          text = Str.from_ascii(n.inspect().to_utf8().concat(bytes)).ok_or("")
          host.print!(text)
          host.exit!(0)
        )
        "#,
    );
    assert!(emitted.count(Pattern::Find(faun_machine::ir::block::Match::Above)) > 0);
}

#[test]
fn a_long_template_copies_repeated_slices_and_writes_two_numbers_directly() {
    let source = r#"
        main!(host) -> (
          seen = host.stdin.read_to_end!()
          bytes = seen.ok_or([])
          name = Str.from_utf8(bytes).ok_or("")
          n = bytes.len() % 1000
          m = n + 17
          host.print!("name=${name}, n=${n}, again=${name}, m=${m}.")
          host.exit!(0)
        )
    "#;
    let emitted = Emitted::of(Stage::Target, source);
    assert_eq!(emitted.function("main!").calls("seq.concat_bytes"), 0);
    let package = support::Package::new("mixed-template", source);
    let compiled = package.compile();
    for input in ["", "Alice", &"x".repeat(1024)] {
        let run = compiled.run(input.as_bytes());
        let length = input.len() % 1000;
        assert_eq!(run.status, 0);
        assert_eq!(
            run.written,
            format!(
                "name={input}, n={length}, again={input}, m={}.",
                length + 17
            )
        );
    }

    let more = source.replace("m=${m}.", "m=${m}. Another ${name}.");
    let emitted = Emitted::of(Stage::Target, &more);
    assert_eq!(emitted.function("main!").calls("seq.concat_bytes"), 1);
}

#[test]
fn interpolation_reserves_one_buffer() {
    let emitted = Emitted::of(Stage::Claims, INTERPOLATION);
    assert_eq!(emitted.count(Pattern::BufferConcat), 1);
    assert_eq!(emitted.count(Pattern::BufferExtend), 0);
    let target = Emitted::of(Stage::Target, INTERPOLATION);
    assert_eq!(target.function("main!").calls("seq.concat_bytes"), 1);
    assert_eq!(target.function("main!").calls("seq.move"), 0);
    assert_eq!(target.function("main!").count(Pattern::Frame(80, 8)), 1);
}

#[test]
fn only_unbounded_byte_sums_check_for_wrap() {
    let x86 = Emitted::of(Stage::Target, INTERPOLATION);
    let writer = x86.function("seq.concat_bytes");
    assert_eq!(writer.calls("nat.fail"), 0);
    assert_eq!(writer.params().len(), 3);
    assert_eq!(writer.count(Pattern::Loop), 1);
    assert_eq!(writer.calls("seq.move"), 0);
    let long = INTERPOLATION.replace("[${a} and ${b}]", "[${a} and ${b} then ${a} then ${b}]");
    let wasm = Emitted::of_target(Stage::Target, "wasm32-wasi", &long);
    let checked = wasm.function("seq.concat_bytes");
    assert!(checked.calls("nat.fail") > 0);
    assert_eq!(checked.params().len(), 2);
}

#[test]
fn short_interpolation_keeps_its_joins_on_wasm32() {
    let wasm = Emitted::of_target(Stage::Target, "wasm32-wasi", INTERPOLATION);
    assert!(!wasm.has("seq.concat_bytes"));
    assert!(wasm.function("main!").calls("seq.join.0") > 0);
}

#[test]
fn short_chain_keeps_a_join_routine_already_needed_elsewhere() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          a = Str.from_utf8(args.get(1).ok_or([])).ok_or("")
          args = host.args!()
          b = Str.from_utf8(args.get(2).ok_or([])).ok_or("")
          host.print!(a.concat(b))
          host.print!("[${a} and ${b}]")
          host.exit!(0)
        )
        "#,
    );
    assert_eq!(emitted.count(Pattern::BufferConcat), 0);
    assert_eq!(emitted.count(Pattern::BufferExtend), 5);
}

/// A long chain pays for the routine writing a chain in one buffer, so a
/// short one beside it is written by it too.
#[test]
fn short_chain_is_written_by_a_routine_a_long_one_needs() {
    let source = r#"
        main!(host) -> (
          args = host.args!()
          a = Str.from_utf8(args.get(1).ok_or([])).ok_or("")
          args = host.args!()
          b = Str.from_utf8(args.get(2).ok_or([])).ok_or("")
          host.print!(a.concat(b))
          host.print!("[${a} and ${b}]")
          host.print!("<${a}, ${b}, ${a}, ${b} and ${a}>")
          host.exit!(0)
        )
        "#;
    let emitted = Emitted::of(Stage::Claims, source);
    assert_eq!(emitted.count(Pattern::BufferConcat), 2);
    let wasm = Emitted::of_target(Stage::Claims, "wasm32-wasi", source);
    assert_eq!(wasm.count(Pattern::BufferConcat), 1);
}

/// A name borrowed from the list being walked cannot grow where it lies,
/// so the line it starts is written in one buffer.
#[test]
fn chain_starting_with_a_borrowed_piece_is_written_in_one_buffer() {
    let source = r#"
        Named = {name: Str, size: Nat, rank: Nat}

        lines : List(Named) -> Str
        lines(named) -> named.map(|n| "${n.name} is ${n.rank}: ${n.size} bytes, ${n.rank} of ${n.size};").join("")

        main!(host) -> (
          text = Str.from_utf8(host.stdin.read_to_end!().ok_or([])).ok_or("")
          named = text.split(" ").enumerate().map(|(rank, name)| {name, size: name.len(), rank})
          host.print!(lines(named))
          host.print!(lines(named.drop(1)))
          host.exit!(0)
        )
        "#;
    let emitted = Emitted::of(Stage::Claims, source);
    assert_eq!(emitted.count(Pattern::BufferConcat), 1);
    let program = support::Package::new("borrowed-first", source).compile();
    let ran = program.run(b"ab c");
    assert_eq!(ran.status, 0);
    assert_eq!(
        ran.written,
        "ab is 0: 2 bytes, 0 of 2;c is 1: 1 bytes, 1 of 1;c is 1: 1 bytes, 1 of 1;"
    );
}

/// The text a fold carries leads each chain and may grow where it lies,
/// so its joins are kept.
#[test]
fn chain_starting_with_a_carried_text_keeps_its_joins() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          text = args.fold("", |text, arg| (
            piece = Str.from_utf8(arg).ok_or("")
            "${text}${piece} and ${piece}, ${piece} or ${piece};"
          ))
          host.print!(text)
          host.exit!(0)
        )
        "#,
    );
    assert_eq!(emitted.count(Pattern::BufferConcat), 0);
}

#[test]
fn prefix_with_another_reader_is_kept() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          text = Str.from_utf8(args.get(1).ok_or([])).ok_or("")
          prefix = "[".concat(text)
          full = prefix.concat("]").concat(text)
          host.print!(prefix)
          host.print!(full)
          host.exit!(0)
        )
        "#,
    );
    assert_eq!(emitted.count(Pattern::BufferConcat), 0);
    assert_eq!(emitted.count(Pattern::BufferExtend), 3);
}

#[test]
fn concatenation_stays_before_an_effect() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        main!(host) -> (
          args = host.args!()
          text = Str.from_utf8(args.get(1).ok_or([])).ok_or("")
          prefix = "[".concat(text)
          host.print!("ready")
          host.println!(prefix.concat("]"))
          host.exit!(0)
        )
        "#,
    );
    assert_eq!(emitted.count(Pattern::BufferConcat), 0);
    assert_eq!(emitted.count(Pattern::BufferExtend), 3);
}

/// x86-64 returns six results in registers, so a record of three numbers
/// is returned in three of them and never built in memory.
#[test]
fn record_is_returned_as_its_fields() {
    let emitted = Emitted::of(
        Stage::Target,
        "
        Tree : [Leaf, Node(Tree, U32, Tree)]

        Span = {least: U32, most: U32, count: U32}

        build : (Nat, U32) -> Tree
        build(0, _) -> Leaf
        build(depth, key) -> Node(build(depth - 1, key * 2), key, build(depth - 1, key * 2 + 1))

        span : Tree -> Span
        span(Leaf) -> {least: 4294967295, most: 0, count: 0}
        span(Node(left, key, right)) -> (
          below = span(left)
          above = span(right)
          {
            least: below.least.min(key).min(above.least),
            most: below.most.max(key).max(above.most),
            count: below.count + above.count + 1,
          }
        )

        main!(host) -> (
          args = host.args!()
          found = span(build(args.len() + 3, 1))
          host.exit!(U8.wrap(found.least + found.most + found.count))
        )
        ",
    );
    let span = emitted.function("build+span");
    assert_eq!(span.params().len(), 2);
    assert!(!span.params().contains(&Class::Address));
    assert_eq!(span.returns(), &[bounded(u64::from(u32::MAX)); 3]);
    assert_eq!(
        span.count(Pattern::CallPrefix("nat.allocate")),
        0,
        "{span:?}"
    );
}

/// An entry is two numbers of four bytes and one of one.
#[test]
fn record_appended_is_stored_once() {
    let cost = StepCost::of(
        "
        Entry = {id: U32, score: U32, flags: U8}

        parse : Nat -> Entry
        parse(at) -> {id: U32.wrap(at), score: U32.wrap(at * 7), flags: U8.wrap(at)}

        entries : (List(Entry), Nat) -> List(Entry)
        entries(items, 0) -> items
        entries(items, left) -> entries(items.append(parse(left)), left - 1)

        score : (List(Entry), Nat) -> U32
        score(items, at) ->
          if items.get(at) is Ok(entry) then entry.score + entry.id + U32.wrap(entry.flags) else 0

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          items = entries([], input.stdin.len())
          \"${score(items, items.len() / 3)} ${score(items, items.len() / 2)} ${score(items, 7)}\"
        )
        ",
    );
    assert_eq!(cost.printed(), "1206 900 1737");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert!(
        (9 * STEPS..10 * STEPS).contains(&cost.stored_bytes()),
        "{cost:?}"
    );
}

#[test]
fn checking_a_string_suffix_does_not_allocate() {
    let cost = StepCost::of(
        "
        count : (Str, Nat, Nat) -> Nat
        count(_, 0, matches) -> matches
        count(line, left, matches) -> (
          suffix = if left % 2 == 0 then \"fé\" else \"fè\"
          count(line, left - 1, matches + line.ends_with(suffix).select(1, 0))
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          line = Str.from_ascii(input.stdin).ok_or(\"\").concat(\"café\")
          count(line, input.stdin.len(), 0).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "100");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

#[test]
fn tagged_value_appended_is_stored_in_the_list() {
    let cost = StepCost::of(
        "
        Shape : [Dot, Circle(U32), Box(U32, U32)]

        shape : U32 -> Shape
        shape(at) -> if at % 3 == 0 then Dot if at % 3 == 1 then Circle(at) else Box(at, at + 1)

        shapes : (List(Shape), Nat) -> List(Shape)
        shapes(items, 0) -> items
        shapes(items, left) -> shapes(items.append(shape(U32.wrap(left))), left - 1)

        area : (List(Shape), Nat) -> U32
        area(items, at) -> items.get(at) is (
          Ok(Circle(radius)) then radius * 3
          Ok(Box(width, height)) then width * height
          _ then 0
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          items = shapes([], input.stdin.len())
          \"${area(items, items.len() / 3)} ${area(items, items.len() / 2)} ${area(items, 7)}\"
        )
        ",
    );
    assert_eq!(cost.printed(), "18090 300 579");
    assert!(cost.allocations() < 3, "{cost:?}");
}

/// Each `row` builds one list of six bytes and returns it through as many
/// as three calls.
#[test]
fn list_returned_is_not_copied() {
    let cost = StepCost::of(
        "
        row : (U8, Nat) -> List(U8)
        row(seed, 0) -> [seed, seed + 1, seed + 2, seed + 3, seed + 4, seed + 5]
        row(seed, depth) ->
          if seed % 2 == 0 then row(seed + 3, depth - 1)
          else row(row(seed * 5, depth - 1).get(depth).ok_or(1), depth - 1)

        step : (List(U8), Nat) -> List(U8)
        step(last, 0) -> last
        step(last, left) -> step(row(last.get(left % 6).ok_or(0) + U8.wrap(left), 3), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) ->
          step([], input.stdin.len()).reverse().fold(0, |sum, byte| sum * 3 + byte.to_nat()).inspect()
        ",
    );
    assert_eq!(cost.printed(), "40953");
    let built = cost.calls_to("seq.grow");
    assert!(built >= STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), built, "{cost:?}");
    assert_eq!(
        cost.calls_to("seq.own") + cost.calls_to("seq.copy"),
        0,
        "{cost:?}"
    );
}

/// `squares` builds its list by appending, so joined to `out` it appends
/// to `out` and builds no list of its own.
#[test]
fn list_joined_to_another_is_built_at_its_end() {
    let cost = StepCost::of(
        "
        squares : (U8, Nat) -> List(U8)
        squares(_, 0) -> []
        squares(from, left) -> [from * from, *squares(from + 1, left - 1)]

        join : (List(U8), Nat) -> List(U8)
        join(out, 0) -> out
        join(out, left) -> join(out.concat(squares(U8.wrap(left), 6)), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) -> join([], input.stdin.len()).fold(0, |sum, byte| sum + byte.to_nat()).inspect()
        ",
    );
    assert_eq!(cost.printed(), "128248");
    assert_eq!(cost.calls_to("seq.copy"), 0, "{cost:?}");
}

/// `squares` is pushed after one element, so it starts from that element:
/// built apart, its six bytes were stored a second time, 93 bytes a step.
#[test]
fn list_pushed_after_an_element_is_built_after_it() {
    let cost = StepCost::of(
        "
        squares : (U8, Nat) -> List(U8)
        squares(_, 0) -> []
        squares(from, left) -> [from * from, *squares(from + 1, left - 1)]

        step : (Nat, Nat) -> Nat
        step(sum, 0) -> sum
        step(sum, left) -> (
          row = [U8.wrap(left), *squares(U8.wrap(left), 6)]
          step(sum + row.get(left % 7).ok_or(0).to_nat(), left - 1)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> step(0, input.stdin.len()).inspect()
        ",
    );
    assert_eq!(cost.printed(), "21074");
    assert_eq!(cost.stored_bytes(), 56 * STEPS, "{cost:?}");
}

/// Nothing is allocated between the appends, so the text is the last
/// block each time it is full and grows where it lies: past its first few
/// hundred bytes, nothing is copied.
#[test]
fn text_appended_alone_grows_where_it_lies() {
    let cost = StepCost::of(
        "
        spelled : (List(U8), Nat) -> List(U8)
        spelled(text, 0) -> text
        spelled(text, left) -> spelled(if left % 3 == 0 then text.append('a').append('b').append('c').append('d') else text.append('c').append('d').append('e'), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) -> spelled([], input.stdin.len()).fold(0, |sum, byte| sum + byte.to_nat()).inspect()
        ",
    );
    assert_eq!(cost.printed(), "66204");
    assert_eq!(cost.copies(), 0, "{cost:?}");
    assert!(cost.calls_to("nat.extend") > 0, "{cost:?}");
}

/// Each step allocates a string after the list, so the list is never the
/// last block when it is full, and grows by a copy.
#[test]
fn list_with_blocks_after_it_grows_by_a_copy() {
    let cost = StepCost::of(
        "
        named : (List(Str), Nat) -> List(Str)
        named(names, 0) -> names
        named(names, left) -> named(names.append(left.inspect()), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) -> named([], input.stdin.len()).fold(0, |sum, name| sum + name.len()).inspect()
        ",
    );
    assert_eq!(cost.printed(), "492");
    assert!(cost.calls_to("seq.grow") > 0, "{cost:?}");
}

/// The list `squares` built is read again after the join, so it stays a
/// list of its own and is copied to the end of `out` once per step.
/// The new row grows from empty, which moves no bytes. The output
/// grows in place between these two input sizes.
#[test]
fn list_joined_and_read_again_is_built_apart() {
    let cost = StepCost::of(
        "
        squares : (U8, Nat) -> List(U8)
        squares(_, 0) -> []
        squares(from, left) -> [from * from, *squares(from + 1, left - 1)]

        join : (List(U8), Nat) -> List(U8)
        join(out, 0) -> out
        join(out, left) -> (
          row = squares(U8.wrap(left), 6)
          join(out.concat(row).append(row.get(left % 6).ok_or(0)), left - 1)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> join([], input.stdin.len()).fold(0, |sum, byte| sum + byte.to_nat()).inspect()
        ",
    );
    assert_eq!(cost.printed(), "145180");
    assert_eq!(cost.calls_to("seq.join"), STEPS, "{cost:?}");
    assert_eq!(cost.copies(), STEPS, "{cost:?}");
}

/// A step adds one word to the text, and a word split from the text is a
/// part of it: no buffer is built for a word.
#[test]
fn word_split_from_a_text_is_a_part_of_it() {
    let cost = StepCost::of(
        "
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          text = Str.from_ascii(input.stdin.flat_map(|_| ['o', 'n', 'e', ' '])).ok_or(\"\")
          text.split(\" \").fold(0, |sum, word| sum + word.len()).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "600");
    assert_eq!(
        cost.calls_to("seq.copy") + cost.calls_to("seq.own"),
        0,
        "{cost:?}"
    );
    assert!(cost.allocations() < STEPS / 4, "{cost:?}");
}

/// Each word is pushed a byte at a time onto a list reversed where the
/// word ends, so it is the bytes of the text counted from where it began:
/// no buffer is built for a word, and none is reversed.
#[test]
fn run_copied_from_a_list_is_a_part_of_it() {
    let cost = StepCost::of(
        "
        words : (List(U8), List(U8), List(List(U8))) -> List(List(U8))
        words([], word, done) -> [word.reverse(), *done].reverse()
        words([byte, *rest], word, done) ->
          if byte == ' ' then words(rest, [], [word.reverse(), *done])
          else words(rest, [byte, *word], done)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          text = input.stdin.flat_map(|_| ['o', 'n', 'e', ' '])
          words(text, [], []).fold(0, |sum, word| sum * 3 % 1009 + word.len()).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "392");
    assert_eq!(
        cost.calls_to("seq.copy") + cost.calls_to("seq.own") + cost.calls_to("seq.reverse"),
        0,
        "{cost:?}"
    );
    assert!(cost.allocations() < STEPS / 4, "{cost:?}");
}

/// The lines of a text, which the library builds the same way: the last
/// line is taken where the text ends, by a match on what was built.
#[test]
fn line_of_a_text_is_a_part_of_it() {
    let cost = StepCost::of(
        "
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          text = Str.from_ascii(input.stdin.flat_map(|_| ['o', 'n', '\\r', '\\n', 'e', '\\n'])).ok_or(\"\")
          text.concat(\"end\").lines().fold(0, |sum, line| sum * 3 % 1009 + line.len()).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "125");
    assert_eq!(
        cost.calls_to("seq.copy") + cost.calls_to("seq.own") + cost.calls_to("seq.reverse"),
        0,
        "{cost:?}"
    );
    assert!(cost.allocations() < STEPS / 4, "{cost:?}");
}

/// A word that is not the bytes of the text as they stand is built: one
/// with each byte changed, one that leaves bytes out, and one that starts
/// from a byte of its own.
#[test]
fn run_of_other_elements_is_built() {
    let built = |step: &str, start: &str, printed: &str| {
        let cost = StepCost::of(&format!(
            "
            words : (List(U8), List(U8), List(List(U8))) -> List(List(U8))
            words([], word, done) -> [word.reverse(), *done].reverse()
            words([byte, *rest], word, done) ->
              if byte == ' ' then words(rest, {start}, [word.reverse(), *done])
              else {step}

            app : {{stdin: List(U8), *}} -> Str
            app(input) -> (
              text = input.stdin.flat_map(|_| ['o', 'n', 'e', ' '])
              words(text, [], []).fold(0, |sum, word| (sum * 3 + word.len() + word.first().ok_or(0).to_nat()) % 1009).inspect()
            )
            "
        ));
        assert_eq!(cost.printed(), printed, "{step}");
        assert!(cost.allocations() >= STEPS, "{step}: {cost:?}");
    };
    built("words(rest, [byte, *word], done)", "['-']", "180");
    built("words(rest, [byte + 1, *word], done)", "[]", "228");
    built(
        "(if byte == 'n' then words(rest, word, done) else words(rest, [byte, *word], done))",
        "[]",
        "303",
    );
}

/// A list built backwards and reversed where it is returned is appended
/// to: no room is made in front of it. Started from a list that is not
/// empty, the walk would return another list, so it stays as it was.
#[test]
fn list_reversed_where_it_is_returned_is_built_forwards() {
    let cost_started = |start: &str| {
        StepCost::of(&format!(
            "
            squares : (Nat, List(Nat)) -> List(Nat)
            squares(0, built) -> built.reverse()
            squares(left, built) -> squares(left - 1, [left * left % 7, *built])

            app : {{stdin: List(U8), *}} -> Str
            app(input) -> input.stdin.fold(0, |sum, _| (
              list = squares(3 + sum % 3, {start})
              (sum * 3 + list.get(1).ok_or(0) + list.len()) % 1009
            )).inspect()
            "
        ))
    };
    let forwards = cost_started("[]");
    assert_eq!(forwards.printed(), "493");
    assert_eq!(forwards.calls_to("seq.reserve"), 0, "{forwards:?}");
    let backwards = cost_started("[sum]");
    assert_eq!(backwards.printed(), "501");
    assert_eq!(backwards.calls_to("seq.reserve"), STEPS, "{backwards:?}");
}

/// The four steps are the same every time round, so the list of them
/// could be built once before the loop.
#[test]
fn gap_list_of_unchanging_values_is_built_once() {
    let cost = StepCost::of(
        "
        walk : (Nat, Nat, Nat) -> Nat
        walk(0, at, _) -> at
        walk(left, at, width) -> (
          steps = [1, width, width + 1, width * 2]
          walk(left - 1, (at + steps.get(left % 4).ok_or(0)) % 10007, width)
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> walk(input.stdin.len(), 0, input.stdin.len() + 97).inspect()
        ",
    );
    assert_eq!(cost.printed(), "9465");
    assert_gap(cost.allocations() == 0, &cost);
}

/// `following` returns `Ok` of three values from a loop, and `walk`
/// destructures it at once, so the three are returned as they are.
#[test]
fn tagged_result_destructured_at_once_is_not_built() {
    let cost = StepCost::of(
        "
        following : (List(U8), List(U8), Nat) -> Result((List(U8), List(U8), Nat), [Done])
        following(perm, _, r) if r == perm.len() then Err(Done)
        following(perm, count, r) -> (
          left = count.get(r).ok_or(1) - 1
          perm = perm.set(r, perm.get(r).ok_or(0) + 1)
          if left > 0 then Ok((perm, count.set(r, left), r))
          else following(perm, count.set(r, 3), r + 1)
        )

        walk : (List(U8), List(U8), Nat, Nat) -> Nat
        walk(_, _, 0, sum) -> sum
        walk(perm, count, left, sum) ->
          if following(perm, count, 0) is Ok((perm, count, r))
          then walk(perm, count, left - 1, sum + r + perm.get(r).ok_or(0).to_nat())
          else sum

        app : {stdin: List(U8), *} -> Str
        app(input) -> walk(List.repeat(0, 200), List.repeat(3, 200), input.stdin.len(), 0).inspect()
        ",
    );
    assert_eq!(cost.printed(), "15207");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

/// Each step joins a separator and a piece to a text nothing else holds,
/// which has room after it but where it grows.
#[test]
fn piece_joined_to_text_with_room_is_written_in_place() {
    let cost = StepCost::of(
        "
        app : {stdin: List(U8), *} -> Str
        app(input) -> List.range(input.stdin.len()).map(|i| \"${i % 10}\").join(\",\")
        ",
    );
    assert!(cost.calls_to("seq.after") < STEPS / 10, "{cost:?}");
}

#[test]
fn only_strings_too_long_for_the_slot_need_a_claim_per_step() {
    let source = r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          words = List.range(input.stdin.len()).map(|i| ["${i % 10}"])
          words.fold([], |all, word| all.concat(word)).join(",")
        )
    "#;
    let inline = StepCost::of(source);
    assert!(inline.calls_to("seq.after") < STEPS / 10, "{inline:?}");
    assert_eq!(inline.calls_to("bounded.own"), 0, "{inline:?}");

    let long = source.replace("${i % 10}", "0123456789abcde${i % 10}");
    let slices = StepCost::of(&long);
    assert!(slices.calls_to("seq.after") >= STEPS, "{slices:?}");
}

#[test]
fn split_skips_empty_fields_only_when_the_filter_is_its_only_reader() {
    let source = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      text = Str.from_ascii(read.ok_or([])).ok_or("")
      parts = text.split(" ")
      words = parts.filter(|word| !word.is_empty())
      host.println!(words.len().inspect())
      host.println!(words.join("|"))
      host.exit!(0)
    )
    "#;
    let both = source.replace(
        "host.println!(words.len()",
        "host.println!(parts.len().inspect())\n      host.println!(words.len()",
    );
    let appends = |s| Emitted::of(Stage::Claims, s).count(Pattern::BufferAppend);
    assert_eq!(appends(source), 2);
    assert_eq!(appends(&both), 3);
    let run = |s: &str, input: &[u8]| {
        let package = support::Package::new("words", s);
        let result = support::run_file(&package.entry(), input);
        assert_eq!(result.status, 0);
        result.written
    };
    assert_eq!(run(source, b" ab  c def  "), "3\nab|c|def\n");
    assert_eq!(run(source, b""), "0\n\n");
    assert_eq!(run(source, b"ab c"), "2\nab|c\n");
    assert_eq!(run(&both, b" ab  c def  "), "7\n3\nab|c|def\n");
}

const PREFIX: &str = r#"
    prefix : (List(U8), List(U8)) -> List(U8)
    prefix([head, *rest], built) if head != '!' then prefix(rest, built.append(head))
    prefix(_, built) -> built

    main!(host) -> (
      read = host.stdin.read_to_end!()
      text = read.ok_or([])
      part = prefix(text, [])
      rest = text.drop(part.len())
      host.println!(Str.from_ascii(part).ok_or(""))
      host.println!(Str.from_ascii(rest).ok_or(""))
      host.exit!(0)
    )
    "#;

#[test]
fn splitting_at_a_forward_prefix_shares_the_input() {
    let library = PREFIX.replace("prefix(text, [])", "text.take_while(|x| x != '!')");
    for source in [PREFIX, &library] {
        let package = support::Package::new("prefix", source);
        let result = support::faun(
            &["emit", "barb", "--after=slices"],
            &package.entry(),
            &[],
            b"",
        );
        assert_eq!(result.status, Some(0));
        assert!(
            result
                .stdout
                .lines()
                .any(|line| { line.contains(".prefix_length(") && line.ends_with(" -> Nat =") })
        );
        for (input, expected) in [
            ("", "\n\n"),
            ("!a", "\n!a\n"),
            ("ab", "ab\n\n"),
            ("ab!c!", "ab\n!c!\n"),
        ] {
            let result = support::run_file(&package.entry(), input.as_bytes());
            assert_eq!(result.status, 0);
            assert_eq!(result.written, expected);
        }
    }
    let changed = PREFIX.replace("built.append(head)", "built.append(42)");
    let offset = PREFIX.replace("drop(part.len())", "drop(part.len() + 1)");
    let unrelated = PREFIX.replace("drop(part.len())", "drop(1)");
    for target in ["mos6502-sim65", "wasm32-wasi", "x86_64-linux"] {
        let appends = |s| Emitted::of_target(Stage::Claims, target, s).count(Pattern::BufferAppend);
        let shared = appends(PREFIX);
        assert_eq!(appends(&library), shared, "{target}");
        assert_eq!(appends(&changed), shared + 1, "{target}");
        assert_eq!(appends(&offset), shared, "{target}");
        assert_eq!(appends(&unrelated), shared + 1, "{target}");
    }
}

#[test]
fn skipping_a_delimiter_preserves_the_prefix_at_end_of_input() {
    let offset = PREFIX.replace("drop(part.len())", "drop(part.len() + 1)");
    let package = support::Package::new("delimiter", &offset);
    for (input, expected) in [("ab!c", "ab\nc\n"), ("ab", "ab\n\n"), ("!", "\n\n")] {
        let result = support::run_file(&package.entry(), input.as_bytes());
        assert_eq!(result.status, 0);
        assert_eq!(result.written, expected);
    }
}

const JOIN_SLICES: &str = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      x = Str.from_utf8(read.ok_or([])).ok_or("")
      host.println!(x.split("a").join("__"))
      host.println!(x.split("b").join("XY"))
      host.println!(x.split("a").join("__").split("b").join("XY"))
      host.exit!(0)
    )
    "#;

#[test]
fn joining_private_slices_preserves_empty_fields_and_utf8() {
    for target in ["mos6502-sim65", "wasm32-wasi", "x86_64-linux"] {
        let code = Emitted::of_target(Stage::Claims, target, JOIN_SLICES);
        assert_eq!(
            code.calls("split_into.counted_runs+join_into"),
            4,
            "{target}"
        );
    }
    let package = support::Package::new("joined", JOIN_SLICES);
    for input in ["", "aa", "ab🙂ba", "élève", "baabaa", "ab"] {
        let result = support::run_file(&package.entry(), input.as_bytes());
        let a = input.replace('a', "__");
        let b = input.replace('b', "XY");
        let both = a.replace('b', "XY");
        assert_eq!(result.status, 0);
        assert_eq!(result.written, format!("{a}\n{b}\n{both}\n"));
    }
}

#[test]
fn joining_slices_keeps_a_list_with_another_reader() {
    let source = JOIN_SLICES.replacen(
        r#"host.println!(x.split("a").join("__"))"#,
        r#"pieces = x.split("a")
           host.println!(pieces.join("__"))
           host.println!(pieces.len().inspect())"#,
        1,
    );
    let code = Emitted::of(Stage::Claims, &source);
    assert_eq!(code.calls("split_into.counted_runs+join_into"), 3);
    let package = support::Package::new("shared", &source);
    let result = support::run_file(&package.entry(), b"aab");
    assert_eq!(result.status, 0);
    assert_eq!(result.written, "____b\n3\naaXY\n____XY\n");
}

#[test]
fn slices_feed_the_consumers_own_step() {
    let source = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      x = Str.from_ascii(read.ok_or([])).ok_or("")
      host.println!(x.split("a").CONSUME)
      host.exit!(0)
    )
    "#;
    for (step, expected) in [
        (r#"join("-")"#, "-bc--d-"),
        (r#"filter(|s| !s.is_empty()).join("-")"#, "bc-d"),
        (r#"filter(|s| s.len() > 1).join("-")"#, "bc"),
        (r#"fold("", |acc, s| acc.concat(s))"#, "bcd"),
        ("map(|s| s.len()).sum().inspect()", "3"),
        ("map(|s| s.len()).inspect()", "[0, 2, 0, 1, 0]"),
    ] {
        let program = source.replace("CONSUME", step);
        let code = Emitted::of(Stage::Claims, &program);
        assert_eq!(code.count(Pattern::BufferAppend), 0, "{step}");
        let package = support::Package::new("consume", &program);
        let result = support::run_file(&package.entry(), b"abcaada");
        assert_eq!(result.status, 0);
        assert_eq!(result.written, format!("{expected}\n"), "{step}");
    }
}

#[test]
fn barb_fuses_a_private_split_before_machine_lowering() {
    let source = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      x = Str.from_ascii(read.ok_or([])).ok_or("")
      args = host.args!()
      separator = Str.from_ascii(args.get(1).ok_or([])).ok_or("")
      parts = x.split(separator)
      host.println!(parts.join("-"))
      host.exit!(0)
    )
    "#;
    let shared = source.replace(
        "host.exit!(0)",
        "host.println!(parts.len().inspect())\n      host.exit!(0)",
    );
    for (text, private) in [(source, true), (&shared, false)] {
        let package = support::Package::new("split", text);
        let result = support::faun(
            &["emit", "barb", "--after=slices"],
            &package.entry(),
            &[],
            b"",
        );
        assert_eq!(result.status, Some(0));
        assert_eq!(
            result.stdout.contains("split_into.counted_runs+join_into("),
            private
        );
        assert_eq!(result.stdout.contains("split_into.counted_runs("), !private);
    }
    let package = support::Package::new("dynamic", source);
    for (separator, expected) in [("", "ababcab\n"), ("ab", "--c-\n")] {
        let result = support::faun(&["run"], &package.entry(), &[separator], b"ababcab");
        assert_eq!(result.status, Some(0));
        assert_eq!(result.stdout, expected);
    }
}

fn has_seeded_join(package: &support::Package) -> bool {
    let result = support::faun(
        &["emit", "barb", "--after=prefixes"],
        &package.entry(),
        &[],
        b"",
    );
    assert_eq!(result.status, Some(0));
    result.stdout.contains("join_into.seeded(")
}

#[test]
fn barb_seeds_private_joins_across_literal_bindings() {
    let source = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      x = Str.from_ascii(read.ok_or([])).ok_or("")
      parts = x.split("a").map(|s| s.len().inspect())
      RENDER
      host.exit!(0)
    )
    "#;
    for (render, private) in [
        (
            r#"host.println!("[".concat(parts.join(", ")).concat("]"))"#,
            true,
        ),
        (
            r#"inside = parts.join(", ")
            host.println!("[".concat(inside).concat("]"))"#,
            true,
        ),
        (
            r#"inside = parts.join(", ")
            host.println!("[${inside}]")"#,
            true,
        ),
        (
            r#"inside = parts.join(", ")
            host.println!("[${inside}]")
            host.println!(inside)"#,
            false,
        ),
    ] {
        let package = support::Package::new("prefix", &source.replace("RENDER", render));
        assert_eq!(has_seeded_join(&package), private, "{render}");
        let run = support::run_file(&package.entry(), b"abcaada");
        assert_eq!(run.status, 0);
        let extra = if private { "" } else { "0, 2, 0, 1, 0\n" };
        assert_eq!(run.written, format!("[0, 2, 0, 1, 0]\n{extra}"));
    }
}

#[test]
fn a_prefixed_join_keeps_the_prefix_when_there_are_no_pieces() {
    let source = r"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      host.println!(List.range(read.ok_or([]).len()).inspect())
      host.exit!(0)
    )
    ";
    let package = support::Package::new("range", source);
    assert!(has_seeded_join(&package));
    for (input, expected) in [("", "[]\n"), ("a", "[0]\n"), ("abc", "[0, 1, 2]\n")] {
        let run = support::run_file(&package.entry(), input.as_bytes());
        assert_eq!(run.status, 0);
        assert_eq!(run.written, expected);
    }
}

#[test]
fn a_split_piece_can_still_pass_through_a_join_unchanged() {
    let source = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      x = Str.from_ascii(read.ok_or([])).ok_or("")
      inside = x.split("a").join(", ")
      host.println!("[${inside}]")
      host.exit!(0)
    )
    "#;
    let package = support::Package::new("pieces", source);
    assert!(!has_seeded_join(&package));
    let run = support::run_file(&package.entry(), b"xyz");
    assert_eq!(run.status, 0);
    assert_eq!(run.written, "[xyz]\n");
}

#[test]
fn formatting_pairs_does_not_build_a_list_for_each_piece() {
    let source = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      x = Str.from_ascii(read.ok_or([])).ok_or("")
      host.println!(x.split("a").map(|s| [s.len(), s.len()]).inspect())
      host.exit!(0)
    )
    "#;
    let code = Emitted::of(Stage::Claims, source);
    // Only the two byte pushes in the decimal formatter can remain.
    assert!(code.count(Pattern::BufferPush) <= 2);
    let package = support::Package::new("pairs", source);
    let run = support::run_file(&package.entry(), b"abca");
    assert_eq!(run.status, 0);
    assert_eq!(run.written, "[[0, 0], [2, 2], [0, 0]]\n");
}

#[test]
fn grouping_does_not_materialize_temporary_strings() {
    let source = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      x = Str.from_ascii(read.ok_or([])).ok_or("")
      host.print!(EXPRESSION)
      host.exit!(0)
    )
    "#;
    for expression in [
        r#"x.concat(":").concat(x).concat("!")"#,
        r#"x.concat(":".concat(x.concat("!")))"#,
        r#"x.concat(":").concat(x.concat("!"))"#,
        r#""${x}:${x}!""#,
    ] {
        let text = source.replace("EXPRESSION", expression);
        let code = Emitted::of(Stage::Claims, &text);
        assert_eq!(code.count(Pattern::BufferConcat), 1, "{expression}");
        assert_eq!(code.count(Pattern::BufferExtend), 0, "{expression}");
        let package = support::Package::new("grouping", &text);
        for input in ["", "abc"] {
            let run = support::run_file(&package.entry(), input.as_bytes());
            assert_eq!(run.status, 0);
            assert_eq!(run.written, format!("{input}:{input}!"));
        }
    }
}

#[test]
fn an_unshared_string_can_still_grow_in_place() {
    let source = r#"
    main!(host) -> (
      read = host.stdin.read_to_end!()
      x = Str.from_ascii(read.ok_or([])).ok_or("")
      host.print!(x.concat("a").concat("b").concat("c"))
      host.exit!(0)
    )
    "#;
    let code = Emitted::of(Stage::Claims, source);
    assert_eq!(code.count(Pattern::BufferConcat), 0);
    assert!(code.count(Pattern::BufferExtend) > 0);
}

#[test]
fn a_private_string_builder_starts_with_its_callers_prefix() {
    let source = r#"
    write : (Nat, Str, Str) -> Str
    write(0, out, _) -> out
    write(n, out, piece) -> write(n - 1, out.concat(piece).concat("!"), piece)

    main!(host) -> (
      read = host.stdin.read_to_end!()
      body = write(read.ok_or([]).len(), "", "ab")
      host.print!("[".concat(body).concat("]"))
      host.exit!(0)
    )
    "#;
    let shared = source.replace("host.exit!", "host.print!(body)\n      host.exit!");
    assert_eq!(
        Emitted::of(Stage::Claims, source).count(Pattern::BufferExtend),
        3
    );
    assert_eq!(
        Emitted::of(Stage::Claims, &shared).count(Pattern::BufferExtend),
        4
    );
    let doubled = source.replace("out.concat(piece)", "out.concat(out)");
    let seeded = source.replace(r#"len(), """#, r#"len(), "x""#);
    for (text, expected) in [
        (source, "[ab!ab!]"),
        (&shared, "[ab!ab!]ab!ab!"),
        (&doubled, "[!!!]"),
        (&seeded, "[xab!ab!]"),
    ] {
        let package = support::Package::new("builder", text);
        let run = support::run_file(&package.entry(), b"ab");
        assert_eq!(run.status, 0);
        assert_eq!(run.written, expected);
    }
}

#[test]
fn seed_only_the_branch_that_builds_a_fresh_list() {
    let source = r#"
        main!(host) -> (
          read = host.stdin.read_to_end!()
          input = read.ok_or([])
          part = if input.len() % 2 == 0 then
            List.range(input.len()).map(|i| U8.wrap(i + 65))
          else input.drop(1)
          host.print!(Str.from_ascii(input.concat(part)).ok_or(""))
          host.exit!(0)
        )
    "#;
    let package = support::Package::new("seed-branch", source);
    let program = package.compile();
    for (input, expected) in [("", ""), ("ab", "abAB"), ("xyz", "xyzyz")] {
        let ran = program.count_calls(input.as_bytes());
        assert_eq!(ran.status, 0);
        assert_eq!(ran.written, expected);
        if input.len().is_multiple_of(2) {
            assert_eq!(ran.calls_to("seq.join"), 0);
        }
    }
    let shared = source.replace(
        "host.exit!",
        "host.print!(Str.from_ascii(part).ok_or(\"\"))\n          host.exit!",
    );
    let package = support::Package::new("seed-shared", &shared);
    assert_eq!(package.compile().run(b"ab").written, "abABAB");
}

#[test]
fn ascii_check_includes_the_initial_bytes_of_a_constant_tuple() {
    let source = r#"
        main!(host) -> (
          args = host.args!()
          (bytes, _) = args.len().times(([65], 0), |(xs, n)| (
            xs.append(U8.wrap(65 + n % 25)), n + 1
          ))
          host.println!(Str.from_ascii(bytes).ok_or("bad"))
          host.exit!(0)
        )
    "#;
    let checks = |source| {
        let emitted = Emitted::of(Stage::Claims, source);
        emitted.count(Pattern::Find(faun_machine::ir::block::Match::Above))
    };
    assert_eq!(checks(source), 0);
    assert!(checks(&source.replace("[65]", "[255]")) > 0);
}

const PROJECTED_FIELDS: &str = r"
        Counter : {key: Nat, count: Nat}
        tick : Counter -> Counter
        tick(Counter({key, count})) -> Counter({key, count: count + (key % 7)})
        main!(host) -> (
          args = host.args!()
          n = args.len()
          xs = List.range(n).map(|k| Counter({key: k + 8, count: 0}))
          ys = List.range(n).fold(xs, |xs, _| xs.map(tick))
          host.println!(ys.map(|c| c.count + (c.key % 7)).sum().inspect())
          host.exit!(0)
        )
    ";

#[test]
fn projects_carried_fields_only_for_agreeing_readers() {
    for (text, op, calls, answer) in [
        (PROJECTED_FIELDS.to_owned(), "Nat.mod(", 3, "2\n"),
        (PROJECTED_FIELDS.replace("% 7", "& 3"), "Nat.and(", 3, "0\n"),
        (
            PROJECTED_FIELDS.replace("c.key % 7", "c.key % 5"),
            "Nat.mod(",
            2,
            "4\n",
        ),
        (
            PROJECTED_FIELDS.replace("c.key % 7", "c.key"),
            "Nat.mod(",
            1,
            "9\n",
        ),
    ] {
        let package = support::Package::new("project-field", &text);
        let result = support::faun(
            &["emit", "barb", "--after=observed"],
            &package.entry(),
            &[],
            b"",
        );
        assert_eq!(result.status, Some(0));
        let sites = result
            .stdout
            .lines()
            .filter(|line| {
                line.contains(op)
                    && (line.ends_with(", 7)") || line.ends_with(", 5)") || line.ends_with(", 3)"))
            })
            .count();
        assert_eq!(sites, calls, "{text}");
        let run = support::run_file(&package.entry(), &[]);
        assert_eq!(run.status, 0);
        assert_eq!(run.written, answer);
    }
}

#[test]
fn only_skips_the_scan_whose_input_survives() {
    let package = support::Package::new(
        "check-forward",
        r#"
        clean : Str -> Str
        clean(s) -> s.split("x").join("y")
        main!(host) -> (
          args = host.args!()
          n = args.len()
          digits = List.range(6).map(|k| '0' + U8.wrap((k + n) % 10))
          code = Str.from_ascii(digits).ok_or("")
          host.println!(clean(code))
          args = host.args!()
          host.println!(clean(args.get(1).and_then(Str.from_utf8).ok_or("axb")))
          host.exit!(0)
        )
    "#,
    );
    let result = support::faun(&["emit", "machine"], &package.entry(), &[], b"");
    assert_eq!(result.status, Some(0));
    assert_eq!(result.stdout.matches("call split_into.").count(), 1);
    let run = support::run_file(&package.entry(), &[]);
    assert_eq!(run.status, 0);
    assert_eq!(run.written, "123456\nayb\n");
}

#[test]
fn returning_an_argument_still_runs_effects() {
    let package = support::Package::new(
        "effect-forward",
        r#"
        import std.host {Host}
        count! : (Host, Nat, Str) => Str
        count!(_, 0, text) -> text
        count!(host, n, text) -> (
          host.print!("+")
          count!(host, n - 1, text)
        )
        main!(host) -> (
          args = host.args!()
          result = count!(host, 3, args.len().inspect())
          host.println!(result)
          host.exit!(0)
        )
    "#,
    );
    let run = support::run_file(&package.entry(), &[]);
    assert_eq!(run.status, 0);
    assert_eq!(run.written, "+++1\n");
}

const LINE_FOLD: &str = r#"
main!(host) -> (
  host.stdin.lines!() is Ok(lines) else return host.exit!(2)
  sum = lines.try_fold(0, |total,line| (
    line.split(":") is [_,value] else return Err(Bad)
    Ok(total + value.len())
  ))
  host.println!("${sum.ok_or(99)}")
  host.exit!(0)
)
"#;

#[test]
fn a_stopped_fold_still_reads_and_validates_the_rest() {
    let package = support::Package::new("stream", LINE_FOLD);
    let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
    assert!(
        result.stdout.contains("lines_after!+List.try_fold("),
        "{}",
        result.stdout
    );
    assert!(result.stdout.contains("Prefix = "));
    for (input, expected) in [
        ("", "0\n"),
        ("a:hi\r\nb:123", "5\n"),
        ("x:\n:abc\n", "3\n"),
        ("too:many:fields", "99\n"),
        ("bad\nx:abc", "99\n"),
    ] {
        let result = support::run_file(&package.entry(), input.as_bytes());
        assert_eq!(result.written, expected);
    }
    let mut invalid = b"bad\n".to_vec();
    invalid.extend(vec![b'x'; 70000]);
    invalid.push(255);
    let result = support::run_file(&package.entry(), &invalid);
    assert_eq!(result.status, 2);
    assert!(result.written.is_empty());
}

#[test]
fn streaming_needs_a_single_reader_and_a_terminating_step() {
    let shared = LINE_FOLD.replace("  sum =", "  host.println!(lines.len().inspect())\n  sum =");
    let divergent = format!(
        "spin : Nat -> Nat\nspin(x) -> spin(x)\n{}",
        LINE_FOLD.replace("total + value.len()", "spin(total + value.len())")
    );
    for source in [shared, divergent] {
        let package = support::Package::new("retained", &source);
        let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
        assert_eq!(result.status, Some(0), "{}", result.stderr);
        assert!(!result.stdout.contains("lines_after!+List.try_fold("));
    }
}

fn read_segments(reader: &str, input: &[u8]) -> support::Called {
    let source = format!(
        "
        app(input) -> (
          n = input.stdin.len()
          cols = List.range(n)
          xs = List.range(n + 1).flat_map(|y| cols.map(|x| y * 10 + x))
          xs.{reader}.inspect()
        )

        main!(host) -> host.run_stdin!(app)
        "
    );
    let package = support::Package::new("segments", &source);
    let run = package.compile().count_calls(input);
    assert_eq!(run.status, 0);
    run
}

#[test]
fn a_fold_carries_its_state_across_flat_map_segments() {
    let reader = "fold(5, |total, item| (2 * total + item) % 1000)";
    assert_eq!(read_segments(reader, b"").written.trim(), "5");
    assert_eq!(read_segments(reader, b"ab").written.trim(), "521");
    // Even one byte per intermediate item would require 10100 stores.
    let run = read_segments(reader, &[0; 100]);
    assert!(run.stored_bytes < 10100, "{}", run.stored_bytes);
}

#[test]
fn a_stopped_reader_must_not_resume_at_the_next_segment() {
    let run = read_segments("take_while(|item| item != 1)", b"ab");
    assert_eq!(run.written.trim(), "[0]");
}

fn has_indexed_reader(barb: &str, reader: &str) -> bool {
    barb.lines().any(|line| {
        // Formatting may fuse another map before the indexed walk.
        let name = line.split('(').next().unwrap_or_default();
        name.contains(reader) && name.ends_with(".indexed")
    })
}

#[test]
fn a_private_product_maps_without_building_the_coordinate_list() {
    let source = "
        import std.combinatorics {product2}

        app(input) -> (
          n = input.stdin.len()
          pairs = product2(List.range(n + 1), List.range(n))
          pairs.map(|(y, x)| y * 10 + x).inspect()
        )

        main!(host) -> host.run_stdin!(app)
    ";
    let shared = source.replace("pairs.map", "pairs.concat(pairs).map");
    let repeated = source.replace(", List.range(n))", ", List.repeat(7, n))");
    let mapped = source.replace(", List.range(n))", ", List.range(n).map(|x| x * x))");
    let shared_columns = source
        .replace(
            "pairs = product2",
            "cols = List.range(n)\n          pairs = product2",
        )
        .replace(", List.range(n))", ", cols)")
        .replace("x).inspect()", "x).concat(cols).inspect()");
    for (text, private, indexed) in [
        (source, true, true),
        (&repeated, true, true),
        (&mapped, true, false),
        (&shared_columns, true, false),
        (&shared, false, false),
    ] {
        let package = support::Package::new("product", text);
        let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
        assert_eq!(result.status, Some(0), "{}", result.stderr);
        let reader = "flat_map_into+List.map.forward";
        assert_eq!(result.stdout.contains(reader), private, "{text}");
        assert_eq!(
            has_indexed_reader(&result.stdout, reader),
            indexed,
            "{text}"
        );
    }
    let package = support::Package::new("rectangle", source);
    let run = support::run_file(&package.entry(), b"ab");
    assert_eq!(run.written.trim(), "[0, 1, 10, 11, 20, 21]");
}

#[test]
fn rectangular_maps_require_matching_strides_and_current_reads_to_overwrite() {
    let source = "
        import std.combinatorics {product2}

        main!(host) -> (
          args = host.args!()
          h = Nat.from_utf8(args.get(1).ok_or([])).ok_or(2)
          w = Nat.from_utf8(args.get(2).ok_or([])).ok_or(3)
          n = Nat.from_utf8(args.get(3).ok_or([])).ok_or(6)
          src = List.range(n).map(U8.wrap)
          dst = product2(List.range(h), List.range(w)).map(|(y, x)| (
            i = y * w + x
            src.get(i).ok_or(99) + 1
          ))
          # Observe the length too so formatting cannot consume the map directly.
          host.println!(dst.len().inspect())
          host.println!(dst.inspect())
          host.exit!(0)
        )
    ";
    for (index, overwrites) in [
        ("y * w + x", true),
        ("y * (w + 1) + x", false),
        ("x * h + y", false),
        ("y * w + x - 1", false),
    ] {
        let text = source.replace("y * w + x", index);
        let package = support::Package::new("pixels", &text);
        let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
        assert_eq!(result.status, Some(0), "{}", result.stderr);
        assert_eq!(
            result.stdout.contains(".indexed.destination("),
            overwrites,
            "{index}"
        );
    }
    let package = support::Package::new("pixels", source);
    for (length, expected) in [("6", "[1, 2, 3, 4, 5, 6]"), ("4", "[1, 2, 3, 4, 100, 100]")] {
        let result = support::faun(&["run"], &package.entry(), &["2", "3", length], b"");
        assert_eq!(result.status, Some(0), "{}", result.stderr);
        assert_eq!(result.stdout.trim(), format!("6\n{expected}"));
    }
}

#[test]
fn a_fold_over_mapped_rows_carries_its_state_across_row_boundaries() {
    let source = "
        import std.combinatorics {product2}

        app(input) -> (
          n = input.stdin.len()
          product2(List.range(n + 1), List.range(n))
            .map(|(y, x)| y * 10 + x)
            .fold(7, |sum, item| sum * 2 + item).inspect()
        )

        main!(host) -> host.run_stdin!(app)
    ";
    let package = support::Package::new("segments", source);
    let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
    assert_eq!(result.status, Some(0), "{}", result.stderr);
    assert!(
        result
            .stdout
            .contains("flat_map_into+List.map.forward+List.fold.indexed(")
    );
    for (input, expected) in [("", "7"), ("ab", "649")] {
        let run = support::run_file(&package.entry(), input.as_bytes());
        assert_eq!(run.written.trim(), expected);
    }
}

#[test]
fn nested_products_replay_the_inner_ranges_and_respect_a_shared_result() {
    let source = "
        import std.combinatorics {product3}

        app(input) -> (
          n = input.stdin.len()
          points = product3(List.range(n), List.range(n + 1), List.range(n + 2))
          points.map(|(a, b, c)| a * 100 + b * 10 + c).inspect()
        )

        main!(host) -> host.run_stdin!(app)
    ";
    let shared = source.replace("points.map", "points.concat(points).map");
    for (text, private) in [(source, true), (shared.as_str(), false)] {
        let package = support::Package::new("volume", text);
        let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
        assert_eq!(result.status, Some(0), "{}", result.stderr);
        assert!(result.stdout.contains(".indexed.indexed("));
        assert_eq!(
            result.stdout.contains("flat_map_into+List.map.forward"),
            private
        );
        let run = support::run_file(&package.entry(), b"a");
        let expected = if private {
            "[0, 1, 2, 10, 11, 12]"
        } else {
            "[0, 1, 2, 10, 11, 12, 0, 1, 2, 10, 11, 12]"
        };
        assert_eq!(run.written.trim(), expected);
    }
}

#[test]
fn a_fold_streams_through_arbitrarily_nested_flat_maps_in_order() {
    let source = "
        app(input) -> (
          n = input.stdin.len()
          points = List.range(n).flat_map(|a|
            List.range(n).flat_map(|b|
              List.range(n).flat_map(|c|
                List.range(n).map(|d| (a, b, c, d)))))
          points.map(|(a, b, c, d)| a * 8 + b * 4 + c * 2 + d)
            .fold(7, |s, x| s * 2 + x).inspect()
        )

        main!(host) -> host.run_stdin!(app)
    ";
    let package = support::Package::new("nested", source);
    let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
    assert_eq!(result.status, Some(0), "{}", result.stderr);
    assert!(
        result
            .stdout
            .contains("flat_map_into+List.map.forward+List.fold(")
    );
    assert!(
        !result
            .stdout
            .lines()
            .any(|line| line.starts_with("List.fold("))
    );
    for (input, expected) in [("", "7"), ("ab", "524271")] {
        let run = support::run_file(&package.entry(), input.as_bytes());
        assert_eq!(run.written.trim(), expected);
    }
}

#[test]
fn three_mapped_outputs_reduce_without_building_the_lists() {
    let source = "
        channels(n) -> (
          xs = List.range(n).map(|i| i + 1)
          (xs.map(|x| x + 2), xs.map(|x| x * 2), xs.map(|x| x * x))
        )

        app(input) -> (
          (a, b, c) = channels(input.stdin.len())
          a.sum() + b.sum() + c.sum()
        ).inspect()

        main!(host) -> host.run_stdin!(app)
    ";
    let package = support::Package::new("channels", source);
    let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
    assert_eq!(result.status, Some(0), "{}", result.stderr);
    assert!(result.stdout.contains("+together("));
    assert!(!result.stdout.contains("List.map.forward+List.fold("));
    for (input, expected) in [("", "0"), ("abcd", "68")] {
        let run = support::run_file(&package.entry(), input.as_bytes());
        assert_eq!(run.written.trim(), expected);
    }
}

#[test]
fn overwrite_skips_only_unchanged_items_of_a_matching_input() {
    let source = "
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(5)
          m = Nat.from_utf8(args.get(2).ok_or([])).ok_or(5)
          src = List.range(n).map(F64.round_of_nat)
          dst = List.range(m).map(|i| if i < 2 then 42.0 else src.get(i).ok_or(99.0))
          host.println!(dst.get(0).ok_or(0.0).inspect())
          host.println!(dst.inspect())
          host.exit!(0)
        )
    ";
    let changed = source.replace("ok_or(99.0)", "ok_or(99.0) + 1.0");
    for (text, reads, expected) in [
        (source, false, "[42.0, 42.0, 2.0, 3.0, 4.0]"),
        (&changed, true, "[42.0, 42.0, 3.0, 4.0, 5.0]"),
    ] {
        let package = support::Package::new("masked", text);
        let result = support::faun(&["emit", "barb"], &package.entry(), &[], b"");
        assert_eq!(result.status, Some(0), "{}", result.stderr);
        let worker = result
            .stdout
            .split("\n\n")
            .find(|f| {
                f.lines()
                    .next()
                    .is_some_and(|line| line.contains(".overwrite("))
            })
            .unwrap();
        assert_eq!(worker.contains("List.drop("), reads, "{worker}");
        let result = support::faun(&["run"], &package.entry(), &["5", "5"], b"");
        assert_eq!(result.stdout.trim(), format!("42.0\n{expected}"));
    }
    let package = support::Package::new("short", source);
    let result = support::faun(&["run"], &package.entry(), &["3", "5"], b"");
    assert_eq!(result.stdout.trim(), "42.0\n[42.0, 42.0, 2.0, 99.0, 99.0]");
}
