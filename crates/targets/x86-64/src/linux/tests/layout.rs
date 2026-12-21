use crate::X86_64_LINUX;
use faun_machine::ir::BufferPosition;
use faun_machine::ir::{Class, legalize, natural::Config};
use faun_machine::programs::{self, BUFFERS};
use faun_machine::targets::Target;

#[test]
fn rejects_foreign_runtime_layouts() {
    let (mut program, main) = programs::program("seven");
    program.define(main, |b, _| {
        let seven = b.constant(Class::Natural, 7);
        let status = b.convert(Class::Word, seven);
        b.ret(&[status]);
    });
    let foreign = legalize(&program, config(32)).unwrap();
    for error in [
        X86_64_LINUX.accepts(&foreign).unwrap_err(),
        X86_64_LINUX.prepare(&foreign).unwrap_err(),
        X86_64_LINUX.compile_machine_ir(&foreign).unwrap_err(),
    ] {
        assert!(error.contains("layout"));
    }
    let native = legalize(&program, config(64)).unwrap();
    assert!(!X86_64_LINUX.compile_machine_ir(&native).unwrap().is_empty());
}

#[test]
fn short_rows_survive_slicing_and_growth() {
    let source = r#"
import std.host {Host}

texts : List(Str)
texts = ["", "éééééééééééé", "abcdefghijklmnopqrstuvw"]

raw : List(List(U8))
raw = [[255, 192], [0, 216], [128]]

main! : Host => []
main!(host) -> (
  args = host.args!()
  at = args.len()
  text = texts.get(at).ok_or("")
  bytes = raw.get(at - 1).ok_or([])
  tail = text.to_utf8().drop(22)
  grown = bytes.append(42)
  result = [text, Str.hex(tail), Str.hex(bytes), Str.hex(grown)].join("|")
  host.print!(result)
  host.exit!(0)
)
"#;
    let machine = super::faun::lower(source, &super::TARGET).unwrap();
    let prepared = super::TARGET.prepare(&machine).unwrap();
    assert_eq!(
        super::shared::execute(&prepared),
        (0, "éééééééééééé|c3a9|ffc0|ffc02a".into())
    );
}

#[test]
fn builds_constant_table_once_outside_loop() {
    let source = r#"
import std.host {Host}

names : List(Str)
names = ["ash", "beech", "elm"]

pick : (Nat, List(Str), Str) -> Str
pick(n, table, last) -> (
  next = table.get(n % table.len()).ok_or("")
  if n == 0 then last.concat(next) else pick(n - 1, table, next)
)

main! : Host => []
main!(host) -> (
  args = host.args!()
  name = pick(args.len() + 4, names, "")
  host.print!(name)
  host.exit!(0)
)
"#;
    let machine = super::faun::lower(source, &super::TARGET).unwrap();
    let entry = machine.function(machine.entry()).body().unwrap();
    // The whole table, rows included, is one object in the image, named at
    // the start of the entry, before the loop.
    assert!(
        machine
            .walk(entry)
            .any(|(op, _)| matches!(op, faun_machine::ir::Op::Known(_)))
    );
    assert_eq!(
        machine
            .every(entry)
            .filter(|op| matches!(
                op,
                faun_machine::ir::Op::Known(_) | faun_machine::ir::Op::BufferPush { .. }
            ))
            .count(),
        1
    );
    let prepared = super::TARGET.prepare(&machine).unwrap();
    assert_eq!(super::shared::execute(&prepared), (0, "beechash".into()));
}

#[test]
fn live_slices_survive_overlapping_reads_and_eof() {
    let source = r"
import std.host {Host}

main! : Host => []
main!(host) -> (
  first = host.stdin.read!(4)
  first is Ok(Data(a)) else return host.exit!(1)
  kept = a.drop(1)
  second = host.stdin.read!(8)
  second is Ok(Data(b)) else return host.exit!(2)
  third = host.stdin.read!(4)
  third is Ok(Data(c)) else return host.exit!(3)
  last = host.stdin.read!(8)
  last is Ok(End) else return host.exit!(4)
  host.print!(Str.hex(c).concat(Str.hex(b)).concat(Str.hex(kept)))
  host.exit!(0)
)
";
    let machine = super::faun::lower(source, &super::TARGET).unwrap();
    let prepared = super::TARGET.prepare(&machine).unwrap();
    assert_eq!(
        super::shared::execute_with_input(&prepared, b"abcdefghijklmnop"),
        (0, "6d6e6f7065666768696a6b6c626364".into())
    );
}

#[test]
fn buffer_room_covers_parameter_range() {
    use faun_machine::ir::{Offset, Width};
    let (mut p, main) = programs::program("main");
    let byte = Class::fixed(8);
    let narrow = Class::Bounded(barb::Bounds::at(128));
    let reserve = p.declare("reserve", &[narrow], &[Class::Buffer(BUFFERS)]);
    p.define(reserve, |b, args| {
        let shape = b.shape(&[byte]);
        let buf = b.buffer_room(BUFFERS, args[0], shape);
        b.ret(&[buf]);
    });
    p.define(main, |b, _| {
        // A 255 literal fits the parameter's eight-bit calling convention.
        let count = b.constant(byte, 255);
        let buf = b.call_one(reserve, &[count]);
        let shape = b.shape(&[byte]);
        let last = b.constant(Class::Word, 254);
        let at = b.buffer_at(BufferPosition::new(buf, last), shape);
        let mark = b.constant(Class::Word, 42);
        b.store(Width::Byte, at, Offset::Bytes(0), mark);
        let back = b.load(Width::Byte, at, Offset::Bytes(0));
        b.keep(buf);
        b.ret(&[back]);
    });
    let prepared = super::TARGET.prepare(&p).unwrap();
    assert!(prepared.globals().len() >= 7 * 8 + 255);
    assert_eq!(super::shared::status(&prepared), 42);
}

#[test]
fn short_buffers_keep_snapshots_across_growth() {
    let source = r"
import std.host {Host}

main! : Host => []
main!(host) -> (
  read = host.stdin.read!(2)
  read is Ok(Data(bytes)) else return host.exit!(1)
  byte = bytes.get(0).ok_or(0)
  a = List.repeat(byte, 7)
  b = List.repeat(byte, 31)
  c = List.repeat(byte, 47)
  d = List.repeat(byte, 93)
  large = List.repeat(byte, 300)
  previous = c.drop(12)
  changed = c.set(12, 17)
  host.print!(Str.hex([a.get(6).ok_or(0), b.get(30).ok_or(0), previous.get(0).ok_or(0), changed.get(12).ok_or(0), d.get(92).ok_or(0), large.get(299).ok_or(0)]))
  host.exit!(0)
)
";
    let machine = super::faun::lower(source, &super::TARGET).unwrap();
    let prepared = super::TARGET.prepare(&machine).unwrap();
    assert_eq!(
        super::shared::execute_with_input(&prepared, b"A"),
        (0, "414141114141".into())
    );
}

fn config(word_bits: u16) -> Config {
    Config {
        word_bits,
        heap: faun_machine::ir::natural::Heap::Globals { bytes: 128 },
        inline_small: true,
        reference_counts: faun_machine::ir::natural::ReferenceCounts::Calls,
        join_routines: false,
        digit_runs: false,
        size_classes: false,
        word_access: faun_machine::ir::natural::WordAccess::Anywhere,
        blocks: faun_machine::ir::block::Native::Nothing,
    }
}
