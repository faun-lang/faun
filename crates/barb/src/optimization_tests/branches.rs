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
    let l = Library::new();
    let (mut program, nat, zero, succ, add) = (l.program, l.nat, l.zero, l.succ, l.add);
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
    let read = sum(&mut program, ty, nat, add);
    Tree {
        p: program,
        nat,
        build,
        read,
    }
}

fn sum(program: &mut Program, ty: TypeId, nat: TypeId, add: FnId) -> FnId {
    let leaf = program.ctor_at(ty, 0);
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
    read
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

#[test]
fn a_fold_can_use_one_shared_answer_or_two_different_ones() {
    for children in [Children::Equal, Children::Different, Children::Effectful] {
        let Tree {
            mut p,
            nat,
            build,
            read,
        } = tree(children);
        let main = p.declare("main", &[nat, nat], nat);
        p.define(main, |b, a| {
            let root = b.call(build, a);
            b.call(read, &[root])
        });
        p.set_entry(main);
        let before = p.clone();
        normalize::simplify(&mut p);
        crate::fuse::branches::fuse(&mut p);
        validate(&p).unwrap();
        assert_eq!(
            calls_to(&p, main, build),
            usize::from(children == Children::Effectful)
        );
        if children != Children::Effectful {
            let worker = super::named(&p, "build+sum");
            assert_eq!(
                calls_to(&p, worker, worker),
                if children == Children::Equal { 1 } else { 2 }
            );
        }
        for depth in [0, 1, 3] {
            let args = vec![
                crate::tests::nat(&p, nat, depth),
                crate::tests::nat(&p, nat, 2),
            ];
            assert_eq!(
                run(&before, main, args.clone(), &mut vec![]),
                run(&p, main, args, &mut vec![])
            );
        }
    }
}

#[test]
fn keep_a_second_reader_and_an_effectful_fold() {
    let Tree {
        mut p,
        nat,
        build,
        read,
    } = tree(Children::Equal);
    let ty = p.function(build).result;
    let tick = p.declare("observe!", &[ty], nat);
    let observe = p.declare("observe", &[ty], nat);
    p.define(observe, |b, a| {
        b.match_(a[0], ty, |b, _, _| b.call(tick, a))
    });
    let main = p.declare("main", &[nat, nat], nat);
    p.define(main, |b, a| {
        let root = b.call(build, a);
        b.call(read, &[root]);
        b.call(observe, &[root]);
        let second = b.call(build, &[a[1], a[0]]);
        b.call(observe, &[second])
    });
    p.set_entry(main);
    let before = p.clone();
    crate::fuse::branches::fuse(&mut p);
    assert_eq!(p, before);
}

fn weighted(p: &mut Program, ty: TypeId, nat: TypeId, changing: bool) -> FnId {
    let leaf = p.ctor_at(ty, 0);
    let succ = p.ctor_at(nat, 1);
    let add = super::named(p, "add");
    let read = p.declare("weighted", &[ty, nat], nat);
    p.define(read, |b, a| {
        b.match_(a[0], ty, |b, c, fields| {
            if c == leaf {
                return b.call(add, &[fields[0], a[1]]);
            }
            let weight = if changing { b.con(succ, &[a[1]]) } else { a[1] };
            let l = b.call(read, &[fields[0], weight]);
            let r = b.call(read, &[fields[1], weight]);
            b.call(add, &[l, r])
        })
    });
    read
}

#[test]
fn combine_only_folds_with_fixed_arguments() {
    for changing in [false, true] {
        let Tree {
            mut p,
            nat,
            build,
            read,
        } = tree(Children::Different);
        let ty = p.function(build).result;
        let weighted = weighted(&mut p, ty, nat, changing);
        let sub = super::named(&p, "sub");
        let main = p.declare("main", &[nat, nat], nat);
        p.define(main, |b, a| {
            let root = b.call(build, a);
            let sum = b.call(read, &[root]);
            let amount = b.number(nat, 3).unwrap();
            let amount = b.known(amount);
            let total = b.call(weighted, &[root, amount]);
            b.call(sub, &[total, sum])
        });
        p.set_entry(main);
        let before = p.clone();
        crate::fuse::branches::fuse(&mut p);
        validate(&p).unwrap();
        assert_eq!(calls_to(&p, main, build), usize::from(changing));
        for depth in [0, 1, 3] {
            let args = vec![
                crate::tests::nat(&p, nat, depth),
                crate::tests::nat(&p, nat, 2),
            ];
            assert_eq!(
                run(&before, main, args.clone(), &mut vec![]),
                run(&p, main, args, &mut vec![])
            );
        }
    }
}

fn countdown(p: &mut Program, ty: TypeId, nat: TypeId, read: FnId) -> FnId {
    let zero = p.ctor_at(nat, 0);
    let add = super::named(p, "add");
    let fold = p.declare("fold", &[nat, ty, nat], nat);
    p.define(fold, |b, a| {
        b.match_(a[0], nat, |b, c, fields| {
            if c == zero {
                return a[2];
            }
            let value = b.call(read, &[a[1], a[0]]);
            let total = b.call(add, &[value, a[2]]);
            b.call(fold, &[fields[0], a[1], total])
        })
    });
    fold
}

#[test]
fn expand_only_small_countdowns_that_remove_a_tree() {
    for (times, changing) in [(3, false), (3, true), (1000, false)] {
        let Tree {
            mut p, nat, build, ..
        } = tree(Children::Different);
        let ty = p.function(build).result;
        let read = weighted(&mut p, ty, nat, changing);
        let fold = countdown(&mut p, ty, nat, read);
        let main = p.declare("main", &[nat, nat], nat);
        p.define(main, |b, a| {
            let root = b.call(build, a);
            let n = b.number(nat, times).unwrap();
            let n = b.known(n);
            b.call(fold, &[n, root, a[1]])
        });
        p.set_entry(main);
        let before = p.clone();
        crate::fuse::branches::fuse(&mut p);
        validate(&p).unwrap();
        let kept = usize::from(changing || times > 3);
        assert_eq!(calls_to(&p, main, build), kept);
        assert_eq!(calls_to(&p, main, fold), kept);
        if times == 3 {
            let args = vec![crate::tests::nat(&p, nat, 2), crate::tests::nat(&p, nat, 1)];
            assert_eq!(
                run(&before, main, args.clone(), &mut vec![]),
                run(&p, main, args, &mut vec![])
            );
        }
    }
}
