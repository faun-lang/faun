//! Finds the types that a numeral allows for an unknown receiver.
//!
//! In `2.pow(3)`, the receiver has the type of the numeral `2`, so it is one of
//! the integer types. In `(-2).abs().pow(3)`, the receiver of `pow` is a result
//! of `abs`, so it is one of the types that `abs` returns for those.

use crate::Symbol;
use crate::check::{Checker, NumeralOperation, PendingMethod, Reach, Ty, View};
use rustc_hash::FxHashMap as HashMap;

/// The number of calls that are followed back to a numeral. In `[x, x.foo()]`,
/// the result of `foo` has the type of its receiver, so following the calls
/// without a limit would not end.
const LONGEST_CHAIN: usize = 8;

#[derive(Clone, Copy)]
enum NumeralKind {
    Integer,
    Decimal,
}

/// The pending numerals and calls, by their resolved types. The first use scans
/// them. Call [`Self::forget`] after a pending method is resolved, because that
/// can change types and add pending methods.
#[derive(Default)]
pub(super) struct NumeralReceivers {
    scanned: Option<Scan>,
}

#[derive(Default)]
struct Scan {
    kinds: HashMap<Ty, NumeralKind>,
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
            let kind = if numeral.scale.is_some() {
                NumeralKind::Decimal
            } else {
                NumeralKind::Integer
            };
            scan.kinds
                .entry(resolve(numeral.ty))
                .or_insert(kind);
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
            let kind = match pending.numeral {
                Some(NumeralOperation::Natural) => Some(NumeralKind::Integer),
                Some(NumeralOperation::Decimal) => Some(NumeralKind::Decimal),
                Some(NumeralOperation::Negation) | None => None,
            };
            if let Some(kind) = kind {
                scan.kinds
                    .entry(resolve(pending.receiver))
                    .or_insert(kind);
            }
            if pending.reach == Reach::Called {
                scan.calls.entry(resolve(pending.result)).or_insert(index);
            }
        }
        scan
    }

    fn types(&self, checker: &Checker<'_>, ty: Ty, longest: usize) -> Vec<Symbol> {
        let prelude = &checker.prelude;
        match self.kinds.get(&ty) {
            Some(NumeralKind::Decimal) => return prelude.floats.iter().map(|it| it.ty).collect(),
            Some(NumeralKind::Integer) => {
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
