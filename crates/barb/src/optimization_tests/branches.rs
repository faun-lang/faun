use super::{calls_to, run};
use crate::{FnId, Program, TypeId, constructor, fixture::Library, normalize, validate};

#[derive(Clone, Copy, PartialEq)]
enum Children {
    Equal,
    Different,
    Effectful,
}

struct Tree {
    p: Program,
    nat: TypeId,
    build: FnId,
    read: FnId,
}

fn tree(children: Children) -> Tree {
    let Library {
        mut program,
        nat,
        zero,
        succ,
        add,
        ..
    } = Library::new();
    let ty = program.declare_type("Tree");
    program.define_type(
        ty,
        &[constructor("Leaf", &[nat]), constructor("Fork", &[ty, ty])],
    );
    let leaf = program.ctor_at(ty, 0);
    let fork = program.ctor_at(ty, 1);
    let tick = program.declare("tick!", &[], nat);
    let build = program.declare("build", &[nat, nat], ty);
    program.define(build, |b, a| {
        b.match_(a[0], nat, |b, c, fields| {
            if c == zero {
                if children == Children::Effectful {
                    b.call(tick, &[]);
                }
                return b.con(leaf, &[a[1]]);
            }
            let left = b.call(build, &[fields[0], a[1]]);
            let seed = if children == Children::Different {
                b.con(succ, &[a[1]])
            } else {
                a[1]
            };
            let right = b.call(build, &[fields[0], seed]);
            b.con(fork, &[left, right])
        })
    });
    let read = program.declare("sum", &[ty], nat);
    program.define(read, |b, a| {
        b.match_(a[0], ty, |b, c, fields| {
            if c == leaf {
                return fields[0];
            }
            let left = b.call(read, &[fields[0]]);
            let right = b.call(read, &[fields[1]]);
            b.call(add, &[left, right])
        })
    });
    Tree {
        p: program,
        nat,
        build,
        read,
    }
}

#[test]
fn shares_only_equal_pure_children() {
    for children in [Children::Equal, Children::Different, Children::Effectful] {
        let Tree {
            mut p, nat, build, ..
        } = tree(children);
        p.set_entry(build);
        let before = p.clone();
        normalize::simplify(&mut p);
        validate(&p).unwrap();
        assert_eq!(
            calls_to(&p, build, build),
            if children == Children::Equal { 1 } else { 2 }
        );
        let args = vec![crate::tests::nat(&p, nat, 3), crate::tests::nat(&p, nat, 1)];
        let mut a = vec![];
        let mut b = vec![];
        assert_eq!(
            run(&before, build, args.clone(), &mut a),
            run(&p, build, args, &mut b)
        );
        assert_eq!(a, b);
    }
}
