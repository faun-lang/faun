use super::{Binary, Class, Detail, Program, Relation, Rendering, validate};

/// `double` adds its word to itself; `main` counts down from ten through a
/// loop with a branch, casts an address, and leaves through `stop`, which
/// does not return.
fn program() -> Program {
    let (mut p, main) = Program::new("main");
    let double = p.declare("double", &[Class::Word], &[Class::Word]);
    let stop = p.declare_never("stop", &[Class::Word]);
    let data = p.intern(&[7]);
    p.define(double, |b, params| {
        let sum = b.binary(Binary::Add, params[0], params[0]);
        b.ret(&[sum]);
    });
    p.define(stop, |b, params| {
        b.loop_(params, &[], |b, state| {
            let same = state[0];
            b.continue_(&[same]);
        });
    });
    p.define(main, |b, _| {
        let digit = Class::Bounded(barb::Bounds {
            low: 3,
            high: Some(7),
        });
        let ten = b.constant(Class::Word, 10);
        let spare = b.constant(digit, 0);
        let left = b.loop_(&[ten], &[Class::Word], |b, state| {
            let zero = b.constant(Class::Word, 0);
            let done = b.compare(Relation::Equal, state[0], zero);
            b.exit_if(done, |b| b.break_(&[state[0]]));
            let one = b.constant(Class::Word, 1);
            let next = b.binary(Binary::Sub, state[0], one);
            b.continue_(&[next]);
        });
        let table = b.address_of(data);
        let table = b.convert(Class::Word, table);
        let sum = b.binary(Binary::Add, table, left[0]);
        let sum = b.binary(Binary::Add, sum, spare);
        let doubled = b.call(double, &[sum]);
        b.call(stop, &doubled);
    });
    validate(&p).unwrap();
    p
}

fn bodies(text: &str) -> &str {
    text.split_once("\n\n# f0")
        .map_or(text, |(_, bodies)| bodies)
}

#[test]
fn nests_regions_under_the_instruction_holding_them() {
    let rendered = program().render();
    assert_eq!(
        bodies(&rendered),
        " main
r0():
  v4: word = const 10
  v5: 3..7 = const 0  # placeholder: not a value of its class, and never read as one
  v11: word = loop r6(v4)
    r6(v6: word):
      v7: word = const 0
      v8: word = Equal v6, v7
      if v8 then r4 else r5
        r4():
          Break(v6)
        r5():
          Yield()
      v9: word = const 1
      v10: word = Sub v6, v9
      Continue(v10)
  v12: address = address d0
  v13: word = convert v12 to word
  v14: word = Add v13, v11
  v15: word = Add v14, v5
  v16: word = call double(v15)  # f1
  call stop(v16)  # f2

# f1 double
r1(v0: word):
  v2: word = Add v0, v0
  Return(v2)

# f2 stop
r2(v1: word):
  loop r3(v1)
    r3(v3: word):
      Continue(v3)
"
    );
}

#[test]
fn compact_writes_constants_and_casts_where_they_are_read() {
    let rendered = program().render_with(Rendering {
        functions: None,
        detail: Detail::Compact,
    });
    let body = bodies(&rendered);
    assert!(body.contains("  v11: word = loop r6(10)\n"), "{body}");
    assert!(body.contains("      v8: word = Equal v6, 0\n"), "{body}");
    assert!(body.contains("  v14: word = Add v12, v11\n"), "{body}");
    assert!(body.contains("  v15: word = Add v14, 0\n"), "{body}");
    assert!(!body.contains("const"), "{body}");
    assert!(!body.contains("convert"), "{body}");
}

#[test]
fn prints_chosen_functions_without_data() {
    let program = program();
    let double = program.functions_named("double");
    let rendered = program.render_with(Rendering {
        functions: Some(&double),
        detail: Detail::Full,
    });
    assert!(rendered.contains("fn f1 double(v0: word) -> (word) = r1\n"));
    assert!(rendered.contains("# f1 double\nr1(v0: word):\n"));
    assert!(!rendered.contains("main"), "{rendered}");
    assert!(!rendered.contains("data ="), "{rendered}");
}

#[test]
fn reaches_callees_through_callers() {
    let program = program();
    let named = |name: &str| program.functions_named(name)[0];
    assert_eq!(
        program.reached_from(&[named("main")]),
        [named("main"), named("double"), named("stop")]
    );
    assert_eq!(program.reached_from(&[named("double")]), [named("double")]);
}
