use super::{Ascii, Passed, Step};
use crate::{FnId, TypeId, constructor, fixture::Library, walk};

/// The second comparison is reached only when the first one succeeds.
/// Reverse the operands to check strict inequalities at either end.
fn search(lib: &mut Library, key: u64, reverse: bool, calls: usize) -> (FnId, TypeId) {
    let low = lib.number(key);
    let high = lib.number(key + 2);
    let p = &mut lib.program;
    let list = p.declare_type("List");
    let fields = [lib.nat, list];
    let cons = constructor("Cons", &fields);
    p.define_type(list, &[constructor("Nil", &[]), cons]);
    let nil = p.ctor_at(list, 0);
    let find = p.declare("find", &[list, lib.nat], lib.nat);
    p.define(find, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                return args[1];
            }
            let k = b.known(low);
            let x = fields[0];
            let operands = if reverse { [k, x] } else { [x, k] };
            let test = b.call(lib.less_than, &operands);
            b.match_(test, lib.bool_, |b, tag, _| {
                if tag == lib.false_ {
                    return args[1];
                }
                let end = b.known(high);
                let stop = b.call(lib.equals, &[x, end]);
                b.match_(stop, lib.bool_, |b, tag, _| {
                    if tag == lib.true_ {
                        return args[1];
                    }
                    for _ in 1..calls {
                        b.call(find, &[fields[1], args[1]]);
                    }
                    b.call(find, &[fields[1], args[1]])
                })
            })
        })
    });
    p.set_entry(find);
    (find, list)
}

#[test]
fn byte_intervals_agree_with_individual_steps() {
    for key in [0, 1, 2, 63, 126, 127, 128, 253, 254, 255, 256] {
        for reverse in [false, true] {
            let mut lib = Library::new();
            let (find, list) = search(&mut lib, key, reverse, 1);
            let p = &lib.program;
            let ascii = Ascii {
                program: p,
                recognised: &p.recognised(),
            };
            let (shape, _) = ascii.number_list(list).unwrap();
            let body = walk::spine(p, find).unwrap().step.body;
            let steps = ascii.steps(find, body, &shape, false);
            assert_eq!(steps.len(), 256);
            for byte in 0..=u8::MAX {
                let x = u64::from(byte);
                let fields = [Passed::Number(x), Passed::Rest];
                let exact = ascii.round(find).cell(body, fields);
                let keep = if reverse { key < x } else { x < key };
                let expected = (keep && x != key + 2).then_some(Step { counter: None });
                assert!(
                    exact == expected && exact == steps[usize::from(byte)],
                    "{key} {reverse} {x}"
                );
            }
        }
    }
}

#[test]
fn a_second_recursive_call_prevents_skipping_the_byte() {
    let mut lib = Library::new();
    let (find, _) = search(&mut lib, 1, true, 2);
    let p = &lib.program;
    let ascii = Ascii {
        program: p,
        recognised: &p.recognised(),
    };
    let body = walk::spine(p, find).unwrap().step.body;
    assert!(
        ascii
            .round(find)
            .cell(body, [Passed::Number(7), Passed::Rest])
            .is_none()
    );
}
