//! Reads a call's result from its argument when the function returns that
//! argument unchanged.
//!
//! A function that walks over a record often returns the fields that it never
//! changes. The caller already holds those values, so this pass uses the
//! argument in place of the result. Nothing reads the result any more, and
//! pruning removes it from the function's signature. The field then no longer
//! has to be returned.
//!
//! A tail call that is part of a cycle of tail calls keeps its results. If a
//! result were read from an argument instead, the call would no longer be in
//! tail position, and each round of the cycle would use more stack.
//!
//! The pass finds these results for all functions together, through branches,
//! loops and calls, including recursive calls. It assumes that every result
//! echoes a parameter until it finds a path that returns something else.

use std::collections::{HashMap, HashSet};

use super::rewrite::{self, Rebuild};
use super::{Builder, Exit, Op, Program, RegionId, Terminator, ValueId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Echo {
    /// No path to the result has been examined yet.
    Open,
    /// Every path returns this parameter unchanged.
    Param(usize),
    /// Some path returns something else, or two paths return different
    /// parameters.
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

/// The most values that one trace visits before it gives up with
/// [`Echo::Other`].
const MOST_STEPS: usize = 512;

/// Replaces each call result that echoes an argument with the argument. Returns
/// `None` if there is no such result.
///
/// It does nothing once layouts are chosen. Claims are placed after this pass,
/// so they account for a value that is now held across a call.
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

/// Returns the results of each tail call that is part of a cycle of tail calls.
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
    /// Returns the results of `op` that echo an argument, each with that
    /// argument.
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

/// Returns the echo of each result of each function. It repeats until no
/// function's answer changes.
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
    // A result is still open if no path returns it, which means that the
    // function never returns.
    for echo in echoes.iter_mut().flatten() {
        if *echo == Echo::Open {
            *echo = Echo::Other;
        }
    }
    echoes
}

struct Tracer<'a> {
    source: &'a Program,
    /// The index of the instruction that writes each value, and the value's
    /// position among its results.
    writers: Vec<Option<(usize, usize)>>,
    /// The index of each loop parameter's loop, and its position.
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

    /// Returns the echo of each result of the function with this body, based on
    /// the current answers for the functions it calls.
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
                    // A tail call returns the results of the function it calls.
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

    /// Returns the parameter that `value` is equal to on every path, if there
    /// is one.
    ///
    /// Each path's answer is combined with the others. A value that was already
    /// visited, on another path or in an earlier round of a loop, therefore
    /// adds nothing and gives [`Echo::Open`].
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
            // A loop parameter gets its value from the start of the loop and
            // from each `continue`.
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

/// Returns a body and every region inside it, with the body first.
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

/// Returns the regions whose `Break` or `Continue` belongs to this loop. These
/// are its body and the arms of the branches in it, without the bodies of inner
/// loops.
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

    /// So many branches that following each path separately would never finish.
    const BRANCHES: usize = 64;

    /// Returns the echoes of a function with many branches in a row, whose arms
    /// all yield the value from before the branch. If `changes` is set, one arm
    /// of the last branch adds one to it.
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
