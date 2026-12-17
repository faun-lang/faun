//! Preserve a lower bound when the height itself isn't passed to a fold.

use super::{Call, Kind, Operation, Path, Product, Read, Value, Var};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Rows {
    pub(super) width: Var,
    pub(super) pad: u64,
    pub(super) position: Position,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Position {
    // index + remaining <= height (or height * width for flat loops).
    Span {
        index: Var,
        remaining: Var,
        flat: bool,
    },
    // A counted column walk inside a live row. Only usable inside
    // the nonempty arm of the remaining column count.
    Columns {
        row: Var,
        index: Var,
        remaining: Var,
    },
    // Each grid contains at least (row + 1 + pad) * width elements.
    At {
        row: Var,
        column: Option<Var>,
    },
}

#[derive(Default)]
pub(super) struct Locals {
    pub(super) active: Vec<Var>,
    terms: Vec<(Var, Term)>,
}

enum Term {
    Constant(u64),
    Sum(Var, Var),
    Quotient(Var, Var),
    Remainder(Var, Var),
}

impl Locals {
    pub(super) fn truncate(&mut self, level: Var) {
        while self.terms.last().is_some_and(|&(at, _)| at >= level) {
            self.terms.pop();
        }
    }

    pub(super) fn define(&mut self, at: Var, kind: &Kind) {
        let term = match kind {
            Kind::Const { value, .. } if value.high == Some(value.low) => Term::Constant(value.low),
            Kind::Call(call) => match call.recognition.arithmetic.map(|a| a.operation) {
                Some(Operation::Add) => Term::Sum(call.args[0], call.args[1]),
                Some(Operation::Mod) => Term::Remainder(call.args[0], call.args[1]),
                Some(Operation::Div) => Term::Quotient(call.args[0], call.args[1]),
                _ => return,
            },
            _ => return,
        };
        self.terms.push((at, term));
    }

    // A live flat iteration implies a positive width, so its remainder
    // is also a valid column, even if the callee loses that inequality.
    fn split(&self, args: &[Var], index: Var, width: Var) -> Option<(Var, Option<Var>)> {
        let row = args.iter().position(|&arg| {
            matches!(self.get(arg),
                Some(&Term::Quotient(i, w)) if i == index && w == width)
        })?;
        let column = args.iter().position(|&arg| {
            matches!(self.get(arg),
                Some(&Term::Remainder(i, w)) if i == index && w == width)
        });
        Some((row, column))
    }

    fn get(&self, at: Var) -> Option<&Term> {
        self.terms
            .iter()
            .rev()
            .find(|(i, _)| *i == at)
            .map(|(_, term)| term)
    }
}

impl Read<'_, '_> {
    pub(super) fn enter_rows(&self, call: &Call, args: &[&Value], entry: &mut [Value]) {
        for (at, arg) in args.iter().enumerate() {
            let rows = arg
                .rows
                .as_deref()
                .and_then(|r| self.forward(call, *r))
                .or_else(|| self.initial(call, args, arg.elements.as_deref()?));
            entry[at].rows = rows.map(Box::new);
            let grid = arg
                .selected
                .as_deref()
                .filter(|(_, guard)| guard.is_none())
                .and_then(|(r, _)| self.forward_grid(call, *r))
                .or_else(|| self.initial(call, args, arg.product.as_ref()?));
            entry[at].selected = grid.map(|r| Box::new((r, None)));
        }
    }

    fn forward_grid(&self, call: &Call, rows: Rows) -> Option<Rows> {
        let mut next = self.forward(call, rows)?;
        if let Position::At { row, column: None } = next.position
            && let Some(columns) = self.columns(call, rows.width, row)
        {
            next.position = columns;
        }
        Some(next)
    }

    fn forward(&self, call: &Call, rows: Rows) -> Option<Rows> {
        let same = |a: Var, b: Var| {
            self.scope[a].origin.is_some() && self.scope[a].origin == self.scope[b].origin
        };
        let stepping = self.flow.loops[call.callee].as_ref();
        let slot = |v| {
            (0..call.args.len())
                .filter(|&i| same(call.args[i], v))
                .min_by_key(|&i| !stepping.is_some_and(|s| s.stable(i)))
        };
        let (row, column) = match rows.position {
            Position::Columns { row, .. } => {
                return (self.at == call.callee
                    && same(call.args[row], row)
                    && same(call.args[rows.width], rows.width))
                .then_some(rows);
            }
            Position::At { row, column } => (slot(row)?, column.and_then(slot)),
            Position::Span {
                index,
                remaining,
                flat,
            } => {
                if self.at == call.callee {
                    // The pair proof covers every recursive edge. The stride
                    // must still denote the same width on this edge.
                    return same(call.args[rows.width], rows.width).then_some(rows);
                }
                if !self.locals.active.contains(&remaining) {
                    return None;
                }
                if flat {
                    self.locals.split(&call.args, index, rows.width)?
                } else {
                    (slot(index)?, None)
                }
            }
        };
        Some(Rows {
            width: slot(rows.width)?,
            position: Position::At { row, column },
            ..rows
        })
    }

    fn columns(&self, call: &Call, width: Var, row: Var) -> Option<Position> {
        let stride = self.scope[width].origin.as_ref()?;
        for pair in &self.flow.loops[call.callee].as_ref()?.pairs {
            if pair.nonincreasing_sum() {
                for (index, remaining) in [(pair.first, pair.second), (pair.second, pair.first)] {
                    if self.scope[call.args[index]].zero
                        && self.scope[call.args[remaining]].origin.as_ref() == Some(stride)
                    {
                        return Some(Position::Columns {
                            row,
                            index,
                            remaining,
                        });
                    }
                }
            }
        }
        None
    }

    fn initial(&self, call: &Call, args: &[&Value], grids: &Product) -> Option<Rows> {
        let stepping = self.flow.loops[call.callee].as_ref()?;
        for pair in &stepping.pairs {
            if !pair.nonincreasing_sum() {
                continue;
            }
            for (index, remaining) in [(pair.first, pair.second), (pair.second, pair.first)] {
                if !args[index].zero {
                    continue;
                }
                for side in 0..2 {
                    let stride = &grids.factors[side];
                    let Some(width) = args.iter().enumerate().rposition(|(i, v)| {
                        stepping.stable(i) && v.origin.as_ref() == Some(stride)
                    }) else {
                        continue;
                    };
                    if let Some((flat, pad)) =
                        self.padding(args[remaining], stride, &grids.factors[1 - side])
                    {
                        return Some(Rows {
                            width,
                            pad,
                            position: Position::Span {
                                index,
                                remaining,
                                flat,
                            },
                        });
                    }
                }
            }
        }
        None
    }

    fn padding(&self, count: &Value, width: &Path, height: &Path) -> Option<(bool, u64)> {
        let matches = |base: &Path| {
            if count.origin.as_ref() == Some(base) {
                return Some(false);
            }
            let [a, b] = &count.product.as_ref()?.factors;
            ((a == base && b == width) || (b == base && a == width)).then_some(true)
        };
        if let Some(flat) = matches(height) {
            return Some((flat, 0));
        }
        let local = self
            .scope
            .iter()
            .position(|v| v.origin.as_ref() == Some(height))?;
        let &Term::Sum(a, b) = self.locals.get(local)? else {
            return None;
        };
        [(a, b), (b, a)].into_iter().find_map(|(base, pad)| {
            let &Term::Constant(n) = self.locals.get(pad)? else {
                return None;
            };
            Some((matches(self.scope[base].origin.as_ref()?)?, n))
        })
    }
}
