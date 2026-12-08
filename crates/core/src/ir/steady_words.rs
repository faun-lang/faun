//! A natural a loop carries unchanged, converted to a word once before it.
//!
//! A loop passed a natural it only reads, a width or a limit from the
//! arguments, converts it to a number wherever its arithmetic needs one,
//! and each conversion asks whether the natural is an object. The loop
//! passes itself the same natural every time round, so its low word is
//! the same too: it is read once before the loop, and each conversion
//! inside keeps what it kept of that word.
//!
//! Only conversions to a class no wider than the target's word go, since
//! the word read holds all that such a class keeps. Enter through
//! [`steady_words`].

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Exit, Op, Program, RegionId, ValueId};

/// `source` with each conversion of a natural its loop never changes read
/// from one conversion before the loop, for a target whose word is
/// `word_bits` wide. Guarded list builds move here while ownership is implicit.
#[must_use]
pub(super) fn steady_words(source: &Program, word_bits: u16) -> Program {
    let hoisted = super::rotate::hoist_lists(source, word_bits);
    let program = hoisted.as_ref().unwrap_or(source);
    let found = Found::of(program, word_bits);
    if found.loops.is_empty() {
        return hoisted.unwrap_or_else(|| source.clone());
    }
    rewrite::rebuild(
        program,
        &mut SteadyWords {
            found,
            words: HashMap::default(),
        },
    )
}

#[derive(Default)]
struct Found {
    /// Which parameters of each loop, by its body, are read as a word.
    loops: HashMap<RegionId, Vec<usize>>,
    /// The loop parameter each conversion that goes converts.
    conversions: HashMap<ValueId, ValueId>,
}

impl Found {
    fn of(source: &Program, word_bits: u16) -> Self {
        let mut found = Self::default();
        let bodies = source.functions().iter().filter_map(super::Function::body);
        for (op, _) in bodies.flat_map(|body| source.walk_within(body)) {
            let Op::Loop { body, .. } = *op else {
                continue;
            };
            let params = source.values(source.region(body).params);
            for (at, &param) in params.iter().enumerate() {
                if source.class(param) != Class::Natural || !is_steady(source, body, at) {
                    continue;
                }
                let before = found.conversions.len();
                for (op, results) in source.walk_within(body) {
                    let narrow = |class: Class| {
                        class == Class::Word || class.width().is_some_and(|bits| bits <= word_bits)
                    };
                    if matches!(*op, Op::Convert { value } if value == param)
                        && narrow(source.class(results[0]))
                    {
                        found.conversions.insert(results[0], param);
                    }
                }
                if found.conversions.len() > before {
                    found.loops.entry(body).or_default().push(at);
                }
            }
        }
        found
    }
}

/// Whether every `Continue` of the loop of `body` passes it the parameter
/// at `at` as it came: those in its arms, not those of a loop within it.
fn is_steady(source: &Program, body: RegionId, at: usize) -> bool {
    let param = source.values(source.region(body).params)[at];
    let mut regions = vec![body];
    while let Some(region) = regions.pop() {
        for (op, _) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                regions.extend([then_region, else_region]);
            }
        }
        if let Some(exit) = source.region(region).terminator
            && exit.exit == Exit::Continue
            && source.values(exit.values)[at] != param
        {
            return false;
        }
    }
    true
}

struct SteadyWords {
    found: Found,
    /// The word read before its loop for each parameter, in the program
    /// being written.
    words: HashMap<ValueId, ValueId>,
}

impl Pass for SteadyWords {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Loop { initial, body } => {
                let Some(read) = self.found.loops.get(&body).cloned() else {
                    return false;
                };
                let source = rebuild.source();
                let params = source.values(source.region(body).params);
                for at in read {
                    let start = rebuild.value(source.values(initial)[at]);
                    self.words.insert(params[at], b.convert(Class::Word, start));
                }
                rebuild.copy(b, op, results, self);
                true
            }
            Op::Convert { .. } => {
                let converted = self.found.conversions.get(&results[0]);
                let Some(&word) = converted.and_then(|param| self.words.get(param)) else {
                    return false;
                };
                let class = rebuild.source().class(results[0]);
                let kept = if class == Class::Word {
                    word
                } else {
                    b.convert(class, word)
                };
                rebuild.stands_for(results[0], kept);
                true
            }
            _ => false,
        }
    }
}
