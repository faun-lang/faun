//! Warns about a call in a task that may stop the whole thread.
//!
//! A target says so of a routine: `connect! : … where Blocks`. While it runs, no other
//! task can go on. The warning is at the package's own call that leads to the routine.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::context::Context;
use crate::diagnostic::ModuleSite;
use crate::first_order::{self as d, ExprKind};
use crate::specialize::FunctionKey;
use faun_diagnostics::warnings::Warning;

#[expect(clippy::too_many_lines, reason = "one walk over the calls")]
pub(crate) fn warn(program: &d::Program, cx: &mut Context) {
    if !program
        .functions
        .iter()
        .any(|each| each.definition.marks().blocks)
    {
        return;
    }
    let functions = &program.functions;
    let at: HashMap<&FunctionKey, usize> = functions
        .iter()
        .enumerate()
        .map(|(at, function)| (&function.key, at))
        .collect();
    let calls: Vec<Vec<(usize, ModuleSite)>> = functions
        .iter()
        .map(|function| {
            let mut calls = Vec::new();
            // In a task it is a request, and its body does not run.
            if cx.marked.contains_key(&function.key.name) {
                return calls;
            }
            function.for_each_expr(|inner| {
                if let ExprKind::DirectCall(callee, _) = &inner.kind
                    && let Some(&callee) = at.get(callee)
                {
                    calls.push((callee, ModuleSite::new(inner.module, inner.span)));
                }
            });
            calls
        })
        .collect();
    let starts = |at: usize| {
        let provider = functions[at].definition.provider();
        provider.is_some_and(|name| cx.symbols.text(name) == crate::tasks::START)
    };
    let mut in_tasks: Vec<usize> = (0..functions.len())
        .filter(|&at| calls[at].iter().any(|&(callee, _)| starts(callee)))
        .collect();
    let mut seen: HashSet<usize> = in_tasks.iter().copied().collect();
    let mut found = HashSet::default();
    while let Some(at) = in_tasks.pop() {
        for &(callee, site) in &calls[at] {
            if seen.insert(callee) {
                in_tasks.push(callee);
            }
            if cx.package.contains(&site.module)
                && !cx.package.contains(&functions[callee].site.module)
                && let Some(routine) = blocked_in(callee, program, &calls, cx)
            {
                found.insert((site, routine));
            }
        }
    }
    for (site, routine) in found {
        cx.warnings.add(site, Warning::BlocksInTask { routine });
    }
}

/// The routine that blocks which a function of a library reaches by itself.
fn blocked_in(
    from: usize,
    program: &d::Program,
    calls: &[Vec<(usize, ModuleSite)>],
    cx: &Context,
) -> Option<String> {
    let mut waiting = vec![from];
    let mut seen = HashSet::from_iter([from]);
    while let Some(at) = waiting.pop() {
        let function = &program.functions[at];
        if function.definition.marks().blocks {
            let provider = function.definition.provider()?;
            return Some(cx.symbols.text(provider).to_owned());
        }
        for &(callee, _) in &calls[at] {
            let module = program.functions[callee].site.module;
            if !cx.package.contains(&module) && seen.insert(callee) {
                waiting.push(callee);
            }
        }
    }
    None
}
