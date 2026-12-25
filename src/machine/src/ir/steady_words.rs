//! Converts a natural to a word once, before a loop that carries it unchanged.
//!
//! A loop may use a natural that it never changes, such as a width or a limit
//! from the program's arguments. Each time its arithmetic needs a word, it
//! converts the natural, which includes a test of whether the natural is an
//! allocated object. This pass reads the low word once before the loop, and the
//! conversions inside use that word.
//!
//! This only works for a class no wider than the target's word, because the
//! word then has all the bits that the conversion keeps. [`steady_words`] runs
//! the pass.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Exit, Op, Program, RegionId, ValueId};

/// Moves the conversions of naturals that a loop never changes out of the loop.
/// `word_bits` is the width of the target's word. Returns `None` if there are
/// none.
#[must_use]
pub(super) fn steady_words(source: &Program, word_bits: u16) -> Option<Program> {
    let found = Found::of(source, word_bits);
    if found.loops.is_empty() {
        return None;
    }
    let words = HashMap::default();
    Some(rewrite::rebuild(source, &mut SteadyWords { found, words }))
}

#[derive(Default)]
struct Found {
    /// For each loop body, the parameters that are read as a word.
    loops: HashMap<RegionId, Vec<usize>>,
    /// The loop parameter that each removed conversion reads.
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

/// Returns whether every `Continue` of the loop passes on the parameter at `at`
/// unchanged.
pub(super) fn is_steady(source: &Program, body: RegionId, at: usize) -> bool {
    let param = source.values(source.region(body).params)[at];
    source
        .exits(body, Exit::Continue)
        .iter()
        .all(|round| round[at] == param)
}

struct SteadyWords {
    found: Found,
    /// The word that was read before the loop for each parameter, in the new
    /// program.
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
