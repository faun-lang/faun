//! Run the final signature-preserving passes one function at a time.
//! Pruning decides signatures globally, then writes directly to scratch.
//! Rotation writes the last version straight into the output program.

use std::iter::once;

use super::rewrite::{self, Declarations, Pass, Rebuild};
use super::{
    Binary, FunctionId, Op, Program, choices, counters, prune, remainders, rotate, steady,
};

pub(crate) struct FinalPasses {
    pub choices: bool,
    pub remainders: bool,
    pub word: u16,
}

impl FinalPasses {
    pub(crate) fn run(&self, source: &Program) -> Option<Program> {
        let (declared, mut prune) = prune::plan(source);
        let mut output = rewrite::skeleton(source, declared);
        rewrite::reserve_body_storage(source, &mut output);
        let rebuild = Rebuild::new(source);
        let mut buffers = Buffers::new(&output);
        for (id, function) in source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            // Only quotient sharing can change a straight-line function.
            let needs_work = source.every(body).any(|op| match op {
                Op::Loop { .. } => true,
                Op::Binary {
                    op: Binary::Mod, ..
                } => self.remainders,
                _ => false,
            });
            if !needs_work {
                rebuild.function(&mut output, id, body, &mut prune);
                continue;
            }
            reset(&mut buffers.current, id);
            rebuild.function(&mut buffers.current, id, body, &mut prune);
            buffers.finish(id, self, &mut output)?;
        }
        prune::pack(&mut output);
        Some(output)
    }
}

struct Buffers {
    current: Program,
    spare: Program,
}

impl Buffers {
    fn new(output: &Program) -> Self {
        // Keep callee signatures and IDs, but expose only the current body.
        let scratch = || rewrite::empty(output, Declarations::of(output), 0, 0);
        Self {
            current: scratch(),
            spare: scratch(),
        }
    }

    fn finish(&mut self, id: FunctionId, passes: &FinalPasses, output: &mut Program) -> Option<()> {
        let Self { current, spare } = self;
        // Each buffer declares this function first, so its root stays
        // at the same index even when a rewrite swaps the buffers.
        let body = current.functions[id].body().expect("current function");
        if passes.choices && apply(current, spare, id, choices::plan(current, once(body))) {
            std::mem::swap(current, spare);
        }
        if passes.remainders && apply(current, spare, id, remainders::plan(current, passes.word)) {
            std::mem::swap(current, spare);
        }
        if apply(current, spare, id, steady::plan(current, once(body))) {
            std::mem::swap(current, spare);
        }
        if passes.word >= 32 {
            if apply(current, spare, id, counters::plan(current, once(body))) {
                std::mem::swap(current, spare);
            }
            // Carrying a quotient needs another global prune, which may
            // change callees' signatures. Use the whole-program schedule.
            if counters::division::plan(current).is_some() {
                return None;
            }
            if apply(current, spare, id, counters::address::plan(current)) {
                std::mem::swap(current, spare);
            }
        }
        Rebuild::new(current).function(output, id, body, &mut rotate::plan(current, once(body)));
        current.functions[id].definition = super::Definition::Declared(body);
        spare.functions[id].definition = super::Definition::Declared(body);
        Some(())
    }
}

fn apply(source: &Program, output: &mut Program, id: FunctionId, pass: Option<impl Pass>) -> bool {
    let Some(mut pass) = pass else { return false };
    reset(output, id);
    let body = source.functions[id].body().expect("current function");
    Rebuild::new(source).function(output, id, body, &mut pass);
    true
}

fn reset(program: &mut Program, id: FunctionId) {
    program.classes.clear();
    program.convertible.clear();
    program.fitted.clear();
    program.regions.clear();
    program.ops.clear();
    program.operands.clear();
    program.results.clear();
    rewrite::declare(program, id);
}
