//! Reading what a call answers unchanged from what the caller passed it.
//!
//! A function that hands a parameter back unchanged on every path, as a
//! walk over a record hands back the fields it never touches, answers a
//! result its caller already holds. Here each call's result of that kind
//! is read from the argument instead, so the call's result goes unread and
//! pruning takes it out of the function's signature: the field no longer
//! crosses the call either way.
//!
//! A tail call on a cycle of them keeps its results. With one read from an
//! argument it would no longer be in tail position, and each round of the
//! cycle would take more stack.
//!
//! Whether a result echoes a parameter is found for every function at once,
//! through branches, loops and calls, including calls to itself: each is
//! assumed to echo until some path is found answering something else.

use std::collections::{HashMap, HashSet};

use super::rewrite::{self, Rebuild};
use super::{Builder, Exit, Op, Program, RegionId, Terminator, ValueId};

/// What one result is known to answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Echo {
    /// Nothing found yet: no path to it has been seen.
    Open,
    /// This parameter, unchanged, on every path.
    Param(usize),
    /// Something else on some path.
    Other,
}

impl Echo {
    const fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Open, echo) | (echo, Self::Open) => echo,
            (Self::Param(a), Self::Param(b)) if a == b => self,
            _ => Self::Other,
        }
    }
}

/// The most values one trace visits before it answers [`Echo::Other`].
const MOST_STEPS: usize = 512;

/// `source` with each call's result that echoes an argument read from the
/// argument, or `None` where no call has one.
///
/// Only before layouts are chosen: claims are placed later on what the
/// program then reads, so a value held across a call is counted there.
#[must_use]
pub(crate) fn forward_echoes(source: &Program) -> Option<Program> {
    if source.layout.is_some() {
        return None;
    }
    let mut pass = Forward {
        echoes: echoes(source),
        kept: cycle_results(source),
    };
    let mut calls = source.ops.iter().zip(&source.results);
    calls
        .any(|(&op, &results)| !pass.echoed(source, op, source.values(results)).is_empty())
        .then(|| rewrite::rebuild(source, &mut pass))
}

/// The results of each call in tail position on a cycle of such calls.
fn cycle_results(source: &Program) -> HashSet<ValueId> {
    let sites = super::tail::cycles(source).into_values().flatten();
    sites
        .filter_map(|site| source.walk(site.region).next_back())
        .flat_map(|(_, results)| results)
        .copied()
        .collect()
}

struct Forward {
    echoes: Vec<Vec<Echo>>,
    kept: HashSet<ValueId>,
}

impl Forward {
    /// The results of `op` that echo an argument, each with the argument.
    fn echoed(&self, source: &Program, op: Op, results: &[ValueId]) -> Vec<(ValueId, ValueId)> {
        let Op::Call { function, args, .. } = op else {
            return Vec::new();
        };
        let args = source.values(args);
        self.echoes[function.index()]
            .iter()
            .zip(results)
            .filter_map(|(&echo, &result)| match echo {
                Echo::Param(param)
                    if source.class(result) == source.class(args[param])
                        && !self.kept.contains(&result) =>
                {
                    Some((result, args[param]))
                }
                _ => None,
            })
            .collect()
    }
}

impl rewrite::Pass for Forward {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let echoed = self.echoed(rebuild.source(), op, results);
        if echoed.is_empty() {
            return false;
        }
        rebuild.plain(b, op, results);
        for (result, arg) in echoed {
            rebuild.stands_for(result, rebuild.value(arg));
        }
        true
    }
}

/// For each function, what each of its results echoes, solved for every
/// function together from the assumption that each result echoes.
fn echoes(source: &Program) -> Vec<Vec<Echo>> {
    let mut echoes: Vec<Vec<Echo>> = source
        .functions
        .iter_enumerated()
        .map(|(id, function)| {
            let count = source.signature(function.returns.classes()).len();
            let open = function.body().is_some() && id != source.entry();
            vec![if open { Echo::Open } else { Echo::Other }; count]
        })
        .collect();
    let tracer = Tracer::new(source);
    loop {
        let mut changed = false;
        for (id, function) in source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            if id == source.entry() {
                continue;
            }
            let found = tracer.function(&echoes, body, echoes[id.index()].len());
            if found != echoes[id.index()] {
                echoes[id.index()] = found;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // A result no path answers belongs to a function that never returns.
    for echo in echoes.iter_mut().flatten() {
        if *echo == Echo::Open {
            *echo = Echo::Other;
        }
    }
    echoes
}

struct Tracer<'a> {
    source: &'a Program,
    /// The instruction writing each value, and at which position.
    writers: Vec<Option<(usize, usize)>>,
    /// The loop each loop parameter belongs to, and its position.
    loops: HashMap<ValueId, (usize, usize)>,
}

impl<'a> Tracer<'a> {
    fn new(source: &'a Program) -> Self {
        let mut writers = vec![None; source.values_count()];
        let mut loops = HashMap::new();
        for (at, (op, results)) in source.ops.iter().zip(&source.results).enumerate() {
            for (position, value) in source.values(*results).iter().enumerate() {
                writers[value.index()] = Some((at, position));
            }
            if let Op::Loop { body, .. } = *op {
                for (position, &param) in
                    source.values(source.region(body).params).iter().enumerate()
                {
                    loops.insert(param, (at, position));
                }
            }
        }
        Self {
            source,
            writers,
            loops,
        }
    }

    /// What each result of the function with this body echoes, given what
    /// the functions it calls are thought to echo.
    fn function(&self, echoes: &[Vec<Echo>], body: RegionId, count: usize) -> Vec<Echo> {
        let source = self.source;
        let params: HashMap<ValueId, usize> = source
            .values(source.region(body).params)
            .iter()
            .enumerate()
            .map(|(position, &value)| (value, position))
            .collect();
        let mut found = vec![Echo::Open; count];
        for region in regions(source, body) {
            let Some(Terminator { exit, values, .. }) = source.region(region).terminator else {
                continue;
            };
            let values = source.values(values);
            for (result, echo) in found.iter_mut().enumerate() {
                let answer = match exit {
                    Exit::Return => self.trace(echoes, &params, values[result]),
                    // A tail call answers what the callee answers.
                    Exit::TailCall(callee) => match echoes[callee.index()].get(result) {
                        Some(&Echo::Param(param)) => self.trace(echoes, &params, values[param]),
                        Some(&Echo::Open) => Echo::Open,
                        _ => Echo::Other,
                    },
                    _ => continue,
                };
                *echo = echo.meet(answer);
            }
        }
        found
    }

    fn trace(
        &self,
        echoes: &[Vec<Echo>],
        params: &HashMap<ValueId, usize>,
        value: ValueId,
    ) -> Echo {
        let mut seen = HashSet::new();
        self.origin(echoes, params, value, &mut seen)
    }

    /// The parameter `value` is on every path, if one. A trace meets every
    /// path's answer, so a value it has seen, on another path or around a
    /// loop, adds nothing.
    fn origin(
        &self,
        echoes: &[Vec<Echo>],
        params: &HashMap<ValueId, usize>,
        value: ValueId,
        seen: &mut HashSet<ValueId>,
    ) -> Echo {
        if let Some(&param) = params.get(&value) {
            return Echo::Param(param);
        }
        if seen.contains(&value) {
            return Echo::Open;
        }
        if seen.len() >= MOST_STEPS {
            return Echo::Other;
        }
        seen.insert(value);
        let source = self.source;
        if let Some(&(at, position)) = self.loops.get(&value) {
            // A loop's parameter is what starts it and what each turn passes on.
            let Op::Loop { initial, body } = source.ops[at] else {
                unreachable!("a loop parameter's loop");
            };
            let mut echo = self.origin(echoes, params, source.values(initial)[position], seen);
            for region in loop_regions(source, body) {
                if let Some(Terminator {
                    exit: Exit::Continue,
                    values,
                    ..
                }) = source.region(region).terminator
                {
                    let next = self.origin(echoes, params, source.values(values)[position], seen);
                    echo = echo.meet(next);
                }
            }
            echo
        } else if let Some((at, position)) = self.writers[value.index()] {
            self.written(echoes, params, at, position, seen)
        } else {
            Echo::Other
        }
    }

    fn written(
        &self,
        echoes: &[Vec<Echo>],
        params: &HashMap<ValueId, usize>,
        at: usize,
        position: usize,
        seen: &mut HashSet<ValueId>,
    ) -> Echo {
        let source = self.source;
        match source.ops[at] {
            Op::If {
                then_region,
                else_region,
                ..
            } => [then_region, else_region]
                .into_iter()
                .filter_map(|arm| source.yielded(arm))
                .fold(Echo::Open, |echo, yielded| {
                    echo.meet(self.origin(echoes, params, yielded[position], seen))
                }),
            Op::Loop { body, .. } => loop_regions(source, body)
                .into_iter()
                .filter_map(|region| match source.region(region).terminator {
                    Some(Terminator {
                        exit: Exit::Break,
                        values,
                        ..
                    }) => Some(source.values(values)[position]),
                    _ => None,
                })
                .fold(Echo::Open, |echo, broke| {
                    echo.meet(self.origin(echoes, params, broke, seen))
                }),
            Op::Call { function, args, .. } => match echoes[function.index()].get(position) {
                Some(&Echo::Param(param)) => {
                    self.origin(echoes, params, source.values(args)[param], seen)
                }
                Some(&Echo::Open) => Echo::Open,
                _ => Echo::Other,
            },
            _ => Echo::Other,
        }
    }
}

/// Every region of a body, the body first.
fn regions(source: &Program, body: RegionId) -> Vec<RegionId> {
    let mut found = vec![body];
    let mut at = 0;
    while let Some(&region) = found.get(at) {
        for (op, _) in source.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => found.extend([then_region, else_region]),
                Op::Loop { body, .. } => found.push(body),
                _ => {}
            }
        }
        at += 1;
    }
    found
}

/// The regions of one loop's body that a `Break` or `Continue` there
/// leaves: the body and its branches' arms, not the bodies of loops within.
fn loop_regions(source: &Program, body: RegionId) -> Vec<RegionId> {
    let mut found = vec![body];
    let mut at = 0;
    while let Some(&region) = found.get(at) {
        for (op, _) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                found.extend([then_region, else_region]);
            }
        }
        at += 1;
    }
    found
}

#[cfg(test)]
mod tests {
    use super::super::{Binary, Class, validate};
    use super::*;

    /// More branches than a trace could follow one path at a time.
    const BRANCHES: usize = 64;

    /// What a function answers whose every branch yields the value before it
    /// on both arms, with one more added on the last arm where `changes`.
    fn answered(changes: bool) -> Vec<Echo> {
        let (mut program, main) = Program::new("main");
        let walk = program.declare("walk", &[Class::Word], &[Class::Word]);
        program.define(walk, |b, params| {
            let mut value = params[0];
            for branch in 1..=BRANCHES {
                let before = value;
                value = b.if_(
                    params[0],
                    &[Class::Word],
                    |b| b.yield_(&[before]),
                    |b| {
                        if changes && branch == BRANCHES {
                            let one = b.constant(Class::Word, 1);
                            let more = b.binary(Binary::Add, before, one);
                            b.yield_(&[more]);
                        } else {
                            b.yield_(&[before]);
                        }
                    },
                )[0];
            }
            b.ret(&[value]);
        });
        program.define(main, |b, _| {
            let seven = b.constant(Class::Word, 7);
            let answer = b.call_one(walk, &[seven]);
            b.ret(&[answer]);
        });
        validate(&program).unwrap();
        echoes(&program)[walk.index()].clone()
    }

    #[test]
    fn keeps_the_results_of_tail_calls_on_a_cycle() {
        let (mut program, main) = Program::new("main");
        let word = [Class::Word];
        let first = program.declare("first", &word, &word);
        let second = program.declare("second", &word, &word);
        for (function, other) in [(first, second), (second, first)] {
            program.define(function, |b, params| {
                let results = b.if_(
                    params[0],
                    &word,
                    |b| b.yield_(params),
                    |b| {
                        let result = b.call_one(other, params);
                        b.yield_(&[result]);
                    },
                );
                b.ret(&results);
            });
        }
        program.define(main, |b, _| {
            let seven = b.constant(Class::Word, 7);
            let result = b.call_one(first, &[seven]);
            b.ret(&[result]);
        });
        validate(&program).unwrap();
        assert_eq!(echoes(&program)[first.index()], [Echo::Param(0)]);

        let forwarded = forward_echoes(&program).expect("the call from main");
        validate(&forwarded).unwrap();
        assert_eq!(super::super::tail::sites(&forwarded).len(), 2);
    }

    #[test]
    fn follows_a_value_many_branches_share_once() {
        assert_eq!(answered(false), [Echo::Param(0)]);
    }

    #[test]
    fn declines_a_value_one_shared_branch_changes() {
        assert_eq!(answered(true), [Echo::Other]);
    }
}
