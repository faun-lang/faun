use super::{calls_to, library, run};
use crate::{CtorId, Program, Value, constructor, fuse, validate};

fn tree_type() -> (Program, [CtorId; 4]) {
    let mut p = library();
    let t = p.declare_type("Tree");
    p.define_type(
        t,
        &[
            constructor("A", &[]),
            constructor("B", &[]),
            constructor("X", &[t, t]),
            constructor("Y", &[t, t]),
        ],
    );
    let tags = [0, 1, 2, 3].map(|i| p.ctor_at(t, i));
    (p, tags)
}

fn tree(swapped: bool) -> (Program, [CtorId; 4]) {
    let (mut p, tags) = tree_type();
    let t = p.ctor(tags[0]).owner;
    let roots = [tags[2], tags[3]];
    let append = roots.map(|root| {
        let id = p.declare("append", &[t, t], t);
        p.define(id, |b, x| {
            b.match_(x[0], t, |b, c, f| {
                if c == root {
                    let tail = b.call(id, &[f[1], x[1]]);
                    b.con(root, &[f[0], tail])
                } else if swapped {
                    b.con(root, &[x[1], x[0]])
                } else {
                    b.con(root, x)
                }
            })
        });
        id
    });
    let norm = p.declare("norm", &[t], t);
    p.define(norm, |b, x| {
        b.match_(x[0], t, |b, c, f| {
            let Some(i) = roots.iter().position(|&r| r == c) else {
                return x[0];
            };
            let left = b.call(norm, &[f[0]]);
            let right = b.call(norm, &[f[1]]);
            b.call(append[i], &[left, right])
        })
    });
    p.set_entry(norm);
    (p, tags)
}

#[test]
fn mixed_spines_preserve_leaf_order_and_constructor_boundaries() {
    let (mut p, [first, second, sum, product]) = tree(false);
    let original = p.clone();
    fuse::fuse(&mut p);
    validate(&p).unwrap();
    let entry = p.entry();
    assert_eq!(calls_to(&p, entry, entry), 2);
    let mut values = vec![Value(first, vec![]), Value(second, vec![])];
    for _ in 0..3 {
        let mut next = Vec::new();
        for l in &values {
            for r in &values {
                for root in [sum, product] {
                    let tree = Value(root, vec![l.clone(), r.clone()]);
                    let expected = run(&original, entry, vec![tree.clone()], &mut vec![]);
                    assert_eq!(run(&p, entry, vec![tree.clone()], &mut vec![]), expected);
                    next.push(tree);
                }
            }
        }
        values = next;
    }
}

#[test]
fn a_different_base_equation_is_not_an_append() {
    let (mut p, _) = tree(true);
    fuse::fuse(&mut p);
    validate(&p).unwrap();
    assert_eq!(calls_to(&p, p.entry(), p.entry()), 4);
}
