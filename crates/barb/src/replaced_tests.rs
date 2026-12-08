use super::fixture::{Library, enter};
use super::replaced::{DenseLists, mark};
use super::validate::replaces_none_dense;
use super::{FnId, Program, Replaced, TypeId, constructor};

/// A list of naturals and the walk writing `value` over the element `at`
/// counts to: what `List.put` compiles to.
struct Lists {
    program: Program,
    nat: TypeId,
    list: TypeId,
    put: FnId,
}

fn lists() -> Lists {
    let Library {
        program: mut p,
        nat,
        zero,
        succ,
        ..
    } = Library::new();
    let list = p.declare_type("List");
    p.define_type(
        list,
        &[constructor("Nil", &[]), constructor("Cons", &[nat, list])],
    );
    let (nil, cons) = (p.ctor_at(list, 0), p.ctor_at(list, 1));
    let put = p.declare("List.put", &[list, nat, nat], list);
    p.define(put, |b, args| {
        b.match_(args[0], list, |b, ctor, fields| {
            if ctor == nil {
                return b.con(nil, &[]);
            }
            let (head, rest) = (fields[0], fields[1]);
            b.match_(args[1], nat, |b, ctor, fewer| {
                if ctor == zero {
                    b.con(cons, &[args[2], rest])
                } else {
                    debug_assert_eq!(ctor, succ);
                    let later = b.call(put, &[rest, fewer[0], args[2]]);
                    b.con(cons, &[head, later])
                }
            })
        })
    });
    Lists {
        program: p,
        nat,
        list,
        put,
    }
}

/// A definition passing its list to `callee` with the element and value
/// it was passed.
fn calling(lists: &mut Lists, name: &str, callee: FnId) -> FnId {
    let Lists { nat, list, .. } = *lists;
    let id = lists.program.declare(name, &[list, nat, nat], list);
    lists
        .program
        .define(id, |b, args| b.call(callee, &[args[0], args[1], args[2]]));
    id
}

/// The definition replacing an element of a type and the replace it calls,
/// by name.
fn replacer(program: &Program, replaced: Replaced) -> Option<[&str; 2]> {
    let Replaced::By { caller, through } = replaced else {
        return None;
    };
    Some([program.name(caller), program.name(through)])
}

#[test]
fn finds_no_replace_of_a_list_only_passed() {
    let mut lists = lists();
    let Lists { nat, list, .. } = lists;
    let kept = lists.program.declare("kept", &[list, nat], list);
    lists.program.define(kept, |_, args| args[0]);
    enter(&mut lists.program, &[kept]);
    mark(&mut lists.program);
    assert_eq!(lists.program.type_(list).replaced, Replaced::Never);
}

#[test]
fn names_the_definition_calling_a_replace() {
    let mut lists = lists();
    let put = lists.put;
    let bump = calling(&mut lists, "bump", put);
    enter(&mut lists.program, &[bump]);
    mark(&mut lists.program);
    let program = &lists.program;
    assert_eq!(
        replacer(program, program.type_(lists.list).replaced),
        Some(["bump", "List.put"])
    );
}

/// The replace is found in the helper, however many definitions lie
/// between it and the entry.
#[test]
fn finds_a_replace_called_through_a_helper() {
    let mut lists = lists();
    let put = lists.put;
    let helper = calling(&mut lists, "helper", put);
    let outer = calling(&mut lists, "outer", helper);
    enter(&mut lists.program, &[outer]);
    mark(&mut lists.program);
    let program = &lists.program;
    assert_eq!(
        replacer(program, program.type_(lists.list).replaced),
        Some(["helper", "List.put"])
    );
}

/// A type the optimizer makes after the replaces were found is not taken
/// to have none.
#[test]
fn leaves_a_type_made_later_unexamined() {
    let mut lists = lists();
    let put = lists.put;
    let bump = calling(&mut lists, "bump", put);
    enter(&mut lists.program, &[bump]);
    mark(&mut lists.program);
    let later = lists.program.declare_type("Later");
    lists
        .program
        .define_type(later, &[constructor("Later", &[lists.nat])]);
    assert_eq!(lists.program.type_(later).replaced, Replaced::Unexamined);
}

/// A copy of a type, as the target's split makes of a list for each width
/// of its numbers, keeps what was found of the type.
#[test]
fn keeps_a_replace_on_a_copy_of_a_type() {
    let mut lists = lists();
    let put = lists.put;
    let bump = calling(&mut lists, "bump", put);
    enter(&mut lists.program, &[bump]);
    mark(&mut lists.program);
    let list = lists.list;
    let copy = lists
        .program
        .copy_type(list, "#0", &mut |_, _, field, copy| {
            if field == list { copy } else { field }
        });
    let program = &lists.program;
    assert_eq!(
        replacer(program, program.type_(copy).replaced),
        Some(["bump", "List.put"])
    );
}

#[test]
fn rejects_a_replace_of_a_dense_list() {
    let mut lists = lists();
    let put = lists.put;
    let bump = calling(&mut lists, "bump", put);
    enter(&mut lists.program, &[bump]);
    let program = &lists.program;
    assert!(replaces_none_dense(program, &DenseLists::none()).is_ok());
    let rejected = replaces_none_dense(program, &DenseLists::of(program, &[lists.list]))
        .expect_err("a dense list is replaced");
    assert_eq!(rejected.function, Some(bump));
    assert!(
        rejected
            .message
            .contains("`bump` replaces an element of `List`")
    );
}

/// A replace of another list than the dense one is no fault.
#[test]
fn accepts_a_dense_list_nothing_replaces() {
    let mut lists = lists();
    let nat = lists.nat;
    let other = lists.program.declare_type("Other");
    lists.program.define_type(
        other,
        &[constructor("Nil", &[]), constructor("Cons", &[nat, other])],
    );
    let put = lists.put;
    let bump = calling(&mut lists, "bump", put);
    enter(&mut lists.program, &[bump]);
    let program = &lists.program;
    assert!(replaces_none_dense(program, &DenseLists::of(program, &[other])).is_ok());
}
