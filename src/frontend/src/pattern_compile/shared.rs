use super::bodies::{Bodies, BodyId, Part};
use super::joins::call;
use super::{Body, Decision, Definition, Function, Joins, Value, free_in_body};
use crate::Symbol;

/// The most expressions that copies of one body may add. Later passes simplify
/// each copy for its path, but join few of them again.
const COPIED_EXPRESSIONS: usize = 1_024;

/// Replace each body whose copies would add too much by the call of a join.
/// Otherwise a match doubles all that is nested in an arm two paths select, at
/// every level.
pub(super) fn share(functions: &[Function], bodies: &mut Bodies, joins: &Joins) {
    let uses = uses(functions, bodies);
    let mut expressions: Vec<usize> = Vec::with_capacity(uses.len());
    for (id, used) in uses {
        let mut count = emitted_expressions(&bodies[id], &expressions);
        if let Some(Use { paths, name }) = used
            && (paths - 1).saturating_mul(count) > COPIED_EXPRESSIONS
        {
            outline(id, name, bodies, joins);
            count = emitted_expressions(&bodies[id], &expressions);
        }
        expressions.push(count);
    }
}

/// How many paths select a body, in the function of this name.
#[derive(Clone, Copy)]
struct Use {
    paths: usize,
    name: Symbol,
}

/// The use of each body in order. A plan given up leaves bodies unused.
fn uses(functions: &[Function], bodies: &Bodies) -> Vec<(BodyId, Option<Use>)> {
    let mut uses: Vec<_> = bodies.ids().map(|id| (id, None)).collect();
    for function in functions {
        if let Definition::Body(decision) = &function.definition {
            decision.for_each_selection(&mut |selection| {
                count_path(&mut uses[selection.body.index()].1, function.key.name);
            });
        }
    }
    // A body follows those it selects, so its own use is complete by its turn.
    for index in (0..uses.len()).rev() {
        let (id, Some(Use { name, .. })) = uses[index] else {
            continue;
        };
        bodies[id].for_each_part(&mut |part| {
            if let Part::Selection(selection) = part {
                count_path(&mut uses[selection.body.index()].1, name);
            }
        });
    }
    uses
}

fn count_path(used: &mut Option<Use>, name: Symbol) {
    used.get_or_insert(Use { paths: 0, name }).paths += 1;
}

/// How many expressions emitting `body` adds, given how many each body before
/// it adds.
pub(super) fn emitted_expressions(body: &Body, expressions: &[usize]) -> usize {
    let mut count: usize = 0;
    body.for_each_part(&mut |part| match part {
        Part::Unpack(_) => {}
        Part::Expression(expression) => expression.for_each_within(&mut |_| count += 1),
        Part::Try(value) => {
            count += 1;
            value.for_each_within(&mut |_| count += 1);
        }
        Part::Selection(selection) => {
            count = count.saturating_add(expressions[selection.body.index()]);
        }
    });
    count
}

/// Move a body to a join, which takes the locals it reads.
fn outline(id: BodyId, name: Symbol, bodies: &mut Bodies, joins: &Joins) {
    let live = free_in_body(id, bodies);
    let result = bodies.result(id);
    let site = bodies[id].result.site;
    let key = joins.key(name, live.iter().map(|entry| entry.ty).collect(), result);
    let locals = live
        .iter()
        .map(|entry| entry.local)
        .zip((0..).map(Value))
        .collect();
    let call = call(key.clone(), site, &live);
    let body = bodies.replace(id, call);
    let body = bodies.add(body, result);
    joins.define(key, site, Decision::Body { body, locals });
}
