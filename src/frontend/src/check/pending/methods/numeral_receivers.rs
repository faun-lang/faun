//! Finds the types that a numeral allows for an unknown receiver.
//!
//! In `2.pow(3)`, the receiver has the type of the numeral `2`, so it is one of
//! the integer types. In `(-2).abs().pow(3)`, the receiver of `pow` is a result
//! of `abs`, so it is one of the types that `abs` returns for those.

use crate::Symbol;
use crate::check::{Checker, NumeralOperation, PendingMethod, Reach, Ty, View};
use rustc_hash::FxHashMap as HashMap;

/// The length of the longest method chain that is followed back to a numeral.
const LONGEST_CHAIN: usize = 8;

#[derive(Clone, Copy)]
enum Notation {
    Integer,
    Decimal,
}

/// The numerals and the calls that are pending, by the type that inference has
/// for them. The scan is made when it is first needed, and
/// [`Self::forget`] must be called after unification changes a type.
#[derive(Default)]
pub(super) struct NumeralReceivers {
    scanned: Option<Scan>,
}

#[derive(Default)]
struct Scan {
    notations: HashMap<Ty, Notation>,
    /// The index of the first pending call that returns each type.
    calls: HashMap<Ty, usize>,
}

impl NumeralReceivers {
    pub(super) fn forget(&mut self) {
        self.scanned = None;
    }

    /// Returns the types that `receiver` can be. Returns nothing if no numeral
    /// decides it.
    pub(super) fn types(&mut self, checker: &Checker<'_>, receiver: Ty) -> Vec<Symbol> {
        self.scanned
            .get_or_insert_with(|| Scan::new(checker))
            .types(checker, receiver, LONGEST_CHAIN)
    }
}

impl Scan {
    fn new(checker: &Checker<'_>) -> Self {
        let work = &checker.work;
        let resolve = |ty: Ty| checker.env.infer.resolve(ty);
        let mut scan = Self::default();
        let numerals = work
            .held_numerals
            .iter()
            .copied()
            .chain(work.component_numerals..work.pending_numerals.len())
            .map(|index| &work.pending_numerals[index])
            .filter(|numeral| !numeral.resolved);
        for numeral in numerals {
            let notation = if numeral.scale.is_some() {
                Notation::Decimal
            } else {
                Notation::Integer
            };
            scan.notations
                .entry(resolve(numeral.ty))
                .or_insert(notation);
        }
        let methods = work
            .held_methods
            .iter()
            .copied()
            .chain(work.component_methods..work.pending_methods.len());
        for index in methods {
            let pending = &work.pending_methods[index];
            if pending.resolved {
                continue;
            }
            let notation = match pending.numeral {
                Some(NumeralOperation::Natural) => Some(Notation::Integer),
                Some(NumeralOperation::Decimal) => Some(Notation::Decimal),
                Some(NumeralOperation::Negation) | None => None,
            };
            if let Some(notation) = notation {
                scan.notations
                    .entry(resolve(pending.receiver))
                    .or_insert(notation);
            }
            if pending.reach == Reach::Called {
                scan.calls.entry(resolve(pending.result)).or_insert(index);
            }
        }
        scan
    }

    fn types(&self, checker: &Checker<'_>, ty: Ty, longest: usize) -> Vec<Symbol> {
        let prelude = &checker.prelude;
        match self.notations.get(&ty) {
            Some(Notation::Decimal) => return prelude.floats.iter().map(|it| it.ty).collect(),
            Some(Notation::Integer) => {
                return [prelude.nat, prelude.int]
                    .into_iter()
                    .chain(prelude.words.iter().map(|word| word.ty))
                    .collect();
            }
            None => {}
        }
        let (Some(longest), Some(&call)) = (longest.checked_sub(1), self.calls.get(&ty)) else {
            return Vec::new();
        };
        let call = &checker.work.pending_methods[call];
        let receiver = checker.env.infer.resolve(call.receiver);
        returned_types(checker, call, &self.types(checker, receiver, longest))
    }
}

/// Returns the types that `call` returns for a receiver of one of `owners`.
fn returned_types(checker: &Checker<'_>, call: &PendingMethod, owners: &[Symbol]) -> Vec<Symbol> {
    let implementations = checker.env.methods.get(&call.name).into_iter().flatten();
    let mut returned: Vec<Symbol> = implementations
        .filter(|implementation| owners.contains(&implementation.owner))
        .filter_map(|implementation| match implementation.scheme.ty.view() {
            View::Function(_, result) => match result.view() {
                View::Named(owner, _) => Some(owner),
                _ => None,
            },
            _ => None,
        })
        .collect();
    returned.sort_unstable();
    returned.dedup();
    returned
}
