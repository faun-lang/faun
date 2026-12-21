//! Relate flat positions to the coordinates that the program computes.

use crate::facts::{Operation, SequenceOperation};
use crate::numeric::{Evaluation, Kind, Numeric, Var};
use crate::octagon::{Bound, Domain};

use super::{Defined, FunctionWalk};

pub(in crate::solve) fn has_coordinates(numeric: &Numeric) -> bool {
    numeric.functions.iter().any(|function| {
        matches!(&function.evaluation, Evaluation::Body(body) if reads_coordinates(body))
    })
}

pub(in crate::solve) fn reads_coordinates(body: &crate::numeric::Block) -> bool {
    let mut indexed = false;
    let mut multiply = false;
    let mut add = false;
    let mut quotients = Vec::new();
    let mut remainders = Vec::new();
    super::super::visit(body, &mut |term| {
        if let Kind::Call(call) = &term.kind {
            indexed |= matches!(
                call.recognition.sequence,
                Some(SequenceOperation::Drop | SequenceOperation::Replace)
            );
            let &[dividend, divisor] = call.args.as_slice() else {
                return;
            };
            match call
                .recognition
                .arithmetic
                .map(|arithmetic| arithmetic.operation)
            {
                Some(Operation::Mul) => multiply = true,
                Some(Operation::Add) => add = true,
                Some(Operation::Div) => quotients.push((dividend, divisor)),
                Some(Operation::Mod) => remainders.push((dividend, divisor)),
                _ => {}
            }
        }
    });
    (indexed && multiply && add) || quotients.iter().any(|pair| remainders.contains(pair))
}

#[derive(Clone, Copy)]
struct Grid {
    index: Var,
    width: Var,
    row: Var,
    column: Var,
}

#[derive(Default)]
struct Offset {
    rows: Bound,
    columns: Bound,
}

#[derive(Default)]
pub(super) struct Coordinates {
    explicit: Vec<Grid>,
    minima: Vec<(Var, [Var; 2])>,
    divisions: Vec<Var>,
    remainders: Vec<Var>,
    forwards: Vec<(Var, Var)>,
}

impl Coordinates {
    pub(super) fn minimum(&mut self, level: Var, a: Var, b: Var) {
        self.minima.push((level, [a, b]));
    }

    pub(super) fn record(&mut self, value: Var, definition: Option<Defined>) {
        match definition {
            Some(Defined::Operation(Operation::Div, ..)) => self.divisions.push(value),
            Some(Defined::Operation(Operation::Mod, ..)) => self.remainders.push(value),
            _ => {}
        }
    }

    pub(super) fn forward(&mut self, value: Var, source: Var) {
        self.forwards.push((value, source));
    }

    pub(super) fn truncate(&mut self, level: Var) {
        self.explicit
            .truncate(self.explicit.partition_point(|g| g.index < level));
        self.minima
            .truncate(self.minima.partition_point(|&(value, _)| value < level));
        self.forwards
            .truncate(self.forwards.partition_point(|&(value, _)| value < level));
        self.divisions
            .truncate(self.divisions.partition_point(|&value| value < level));
        self.remainders
            .truncate(self.remainders.partition_point(|&value| value < level));
    }
}

impl<D: Domain> FunctionWalk<'_, D> {
    pub(super) fn product_limits(
        &self,
        called: usize,
        args: &[Var],
    ) -> Vec<crate::solve::ProductLimit> {
        let mut limits = Vec::new();
        if !D::DIRECT_FACTS
            || self.plan.loops[called]
                .as_ref()
                .is_none_or(|s| s.pairs.is_empty())
        {
            return limits;
        }
        for factored in self.plan.extents.factored(self.id, self.site) {
            if let Some(high) = self.state.values[factored.other].high {
                limits.push(crate::solve::ProductLimit {
                    product: factored.product,
                    divisor: factored.factor,
                    high,
                });
            }
        }
        for (product, &atom) in args.iter().enumerate() {
            let Some(Defined::Operation(Operation::Mul, a, b)) =
                self.defined[self.grid_source(atom)]
            else {
                continue;
            };
            for (factor, other) in [(a, b), (b, a)] {
                let Some(high) = self.state.values[other].high else {
                    continue;
                };
                for (divisor, &arg) in args.iter().enumerate() {
                    if arg == factor {
                        limits.push(crate::solve::ProductLimit {
                            product,
                            divisor,
                            high,
                        });
                    }
                }
            }
        }
        limits
    }

    pub(super) fn counter_quotient(&self, index: Var, divisor: Var) -> Option<u64> {
        self.plan.loops[self.id]
            .as_ref()?
            .pairs
            .iter()
            .zip(self.induction)
            .filter_map(|(pair, start)| pair.quotient(start.as_ref()?, index, divisor))
            .min()
    }

    pub(super) fn below_product(&self, index: Var, product: Var) -> bool {
        if let Some(r) = self.plan.extents.row(self.id, self.site)
            && r.guard.is_none_or(|g| self.state.values[g].low > 0)
            && self.flat(index, r.width, r.column, |row| {
                self.within_padding(row, r.anchor, r.pad)
            })
        {
            return true;
        }
        let factors = self.plan.extents.at(self.id, self.site).or_else(|| {
            let Defined::Operation(Operation::Mul, first, second) =
                self.defined[self.grid_source(product)]?
            else {
                return None;
            };
            Some([first, second])
        });
        let Some([first, second]) = factors else {
            return false;
        };
        [(first, second), (second, first)]
            .into_iter()
            .any(|(width, height)| {
                self.flat(index, width, None, |row| self.difference(row, height) < 0)
                    || self
                        .grids()
                        .filter(|grid| self.grid_source(grid.width) == self.grid_source(width))
                        .any(|grid| self.neighbour_below(index, grid, height))
            })
    }

    // A position row * width + column is below height * width when
    // both coordinates are in range. The column test also excludes zero width.
    fn flat(
        &self,
        index: Var,
        width: Var,
        known_column: Option<Var>,
        below: impl Fn(Var) -> bool,
    ) -> bool {
        let index = self.grid_source(index);
        self.coordinates.explicit.iter().any(|grid| {
            grid.index == index
                && self.grid_source(grid.width) == self.grid_source(width)
                && below(grid.row)
                && (known_column == Some(grid.column) || self.column_below(grid.column, width))
        })
    }

    // A product traversal supplies the coordinates directly. Keep both
    // possible strides until an extent or a guard identifies the width.
    pub(super) fn record_index(&mut self, index: Var, definition: Option<Defined>) {
        self.coordinates.record(index, definition);
        let Some(Defined::Operation(Operation::Add, a, b)) = definition else {
            return;
        };
        for (base, column) in [(a, b), (b, a)] {
            if let Some(Defined::Operation(Operation::Mul, x, y)) =
                self.defined[self.grid_source(base)]
            {
                for (row, width) in [(x, y), (y, x)] {
                    self.coordinates.explicit.push(Grid {
                        index,
                        width,
                        row,
                        column,
                    });
                }
            }
        }
    }

    // Packed order relations can lose constant shifts. Natural subtraction
    // never increases a row, even when it saturates at zero.
    fn within_padding(&self, mut row: Var, anchor: Var, mut pad: u64) -> bool {
        loop {
            row = self.grid_source(row);
            if self.difference(row, anchor) <= Bound::from(pad) {
                return true;
            }
            match self.defined[row] {
                Some(Defined::Operation(Operation::Monus, a, _)) => row = a,
                Some(Defined::Operation(Operation::Add, a, b)) => {
                    let Some((base, remaining)) =
                        [(a, b), (b, a)].into_iter().find_map(|(base, n)| {
                            Some((base, pad.checked_sub(self.state.values[n].high?)?))
                        })
                    else {
                        return false;
                    };
                    row = base;
                    pad = remaining;
                }
                _ => return false,
            }
        }
    }

    fn column_below(&self, column: Var, width: Var) -> bool {
        if self.offset_below(column, 0, width) {
            return true;
        }
        // min(x, width - n) is strictly below width for positive width
        // and n. The subtraction alone only implies a non-strict bound.
        self.state.values[width].low > 0
            && self.coordinates.minima.iter().any(|&(v, args)| {
                v == column
                    && args.into_iter().any(|arg| {
                        let Some(Defined::Operation(Operation::Monus, base, n)) = self.defined[arg]
                        else {
                            return false;
                        };
                        self.grid_source(base) == self.grid_source(width)
                            && self.state.values[n].low > 0
                    })
            })
    }

    pub(super) fn quotient_below(&self, quotient: Var, height: Var) -> bool {
        let Some(Defined::Operation(Operation::Div, index, width)) =
            self.defined[self.grid_source(quotient)]
        else {
            return false;
        };
        if self.state.values[width].low == 0 && self.state.values[quotient].low == 0 {
            return false;
        }
        let width = self.grid_source(width);
        let height = self.grid_source(height);
        self.defined.iter().enumerate().any(|(product, &defined)| {
            let Some(Defined::Operation(Operation::Mul, left, right)) = defined else {
                return false;
            };
            let factors = (self.grid_source(left), self.grid_source(right));
            (factors == (width, height) || factors == (height, width))
                && self.difference(index, product) < 0
        })
    }

    pub(super) fn neighbour_difference(&self, left: Var, right: Var) -> Option<Bound> {
        self.grids().find_map(|grid| {
            let offset = self.index_offset(left, grid, 6)?;
            let offset = self.shift_index(offset, grid, Operation::Monus, right)?;
            self.index_lower(grid, &offset)
        })
    }

    fn grids(&self) -> impl Iterator<Item = Grid> + '_ {
        let explicit = self
            .coordinates
            .explicit
            .iter()
            .copied()
            .filter(|g| self.column_below(g.column, g.width));
        explicit.chain(self.coordinates.divisions.iter().filter_map(|&row| {
            let Some(Defined::Operation(Operation::Div, index, width)) = self.defined[row] else {
                return None;
            };
            if self.state.values[width].low == 0 && self.state.values[row].low == 0 {
                return None;
            }
            let index = self.grid_source(index);
            let width = self.grid_source(width);
            let column = self.coordinates.remainders.iter().copied().find(|&column| {
                matches!(self.defined[column], Some(Defined::Operation(Operation::Mod, base, divisor))
                if self.grid_source(base) == index && self.grid_source(divisor) == width)
            })?;
            Some(Grid { index, width, row, column })
        }))
    }

    fn neighbour_below(&self, index: Var, grid: Grid, height: Var) -> bool {
        let Some(offset) = self.index_offset(index, grid, 6) else {
            return false;
        };
        self.index_lower(grid, &offset).is_some()
            && (offset.columns <= 0 || self.offset_below(grid.column, offset.columns, grid.width))
            && self.offset_below(grid.row, offset.rows, height)
    }

    fn index_offset(&self, index: Var, grid: Grid, depth: u8) -> Option<Offset> {
        let index = self.grid_source(index);
        if index == grid.index {
            return Some(Offset::default());
        }
        let depth = depth.checked_sub(1)?;
        let Defined::Operation(op @ (Operation::Add | Operation::Monus), left, right) =
            self.defined[index]?
        else {
            return None;
        };
        let shifted = |left, right| {
            let base = self.index_offset(left, grid, depth)?;
            self.shift_index(base, grid, op, right)
        };
        shifted(left, right).or_else(|| {
            (op == Operation::Add)
                .then(|| shifted(right, left))
                .flatten()
        })
    }

    fn shift_index(
        &self,
        mut offset: Offset,
        grid: Grid,
        op: Operation,
        amount: Var,
    ) -> Option<Offset> {
        let sign = if op == Operation::Monus { -1 } else { 1 };
        let amount = self.grid_source(amount);
        if amount == grid.width {
            offset.rows = offset.rows.checked_add(sign)?;
        } else if let Some(column) = self.exact[amount].and_then(|n| Bound::try_from(n).ok()) {
            offset.columns = offset.columns.checked_add(column.checked_mul(sign)?)?;
        } else {
            let Defined::Operation(Operation::Mul, left, right) = self.defined[amount]? else {
                return None;
            };
            let (left, right) = (self.grid_source(left), self.grid_source(right));
            let factor = if left == grid.width {
                right
            } else if right == grid.width {
                left
            } else {
                return None;
            };
            let rows = Bound::try_from(self.exact[factor]?)
                .ok()?
                .checked_mul(sign)?;
            offset.rows = offset.rows.checked_add(rows)?;
        }
        if op == Operation::Monus {
            self.index_lower(grid, &offset)?;
        }
        Some(offset)
    }

    fn index_lower(&self, grid: Grid, offset: &Offset) -> Option<Bound> {
        let row = Bound::from(self.state.values[grid.row].low).checked_add(offset.rows)?;
        let column = Bound::from(self.state.values[grid.column].low).checked_add(offset.columns)?;
        if row < 0 || column < 0 {
            return None;
        }
        let width = Bound::from(self.state.values[grid.width].low.max(1));
        row.checked_mul(width)?.checked_add(column)
    }

    fn offset_below(&self, value: Var, by: Bound, limit: Var) -> bool {
        if by.checked_neg().is_some_and(|negative| {
            self.difference(value, limit) < negative
                || self
                    .state
                    .shifts
                    .iter()
                    .any(|shift| shift.variables() == (value, limit) && shift.bound < negative)
        }) {
            return true;
        }
        let value = self.grid_source(value);
        self.defined.iter().enumerate().any(|(sum, &defined)| {
            let Some(Defined::Operation(Operation::Add, left, right)) = defined else {
                return false;
            };
            let (left, right) = (self.grid_source(left), self.grid_source(right));
            let added = if left == value {
                right
            } else if right == value {
                left
            } else {
                return false;
            };
            self.exact[added]
                .and_then(|n| Bound::try_from(n).ok())
                .is_some_and(|known| known >= by)
                && self.difference(sum, limit) < 0
        })
    }

    fn grid_source(&self, mut value: Var) -> Var {
        loop {
            if let Some(Defined::Copy(from)) = self.defined[value] {
                value = from;
            } else if let Ok(at) = self
                .coordinates
                .forwards
                .binary_search_by_key(&value, |&(at, _)| at)
            {
                value = self.coordinates.forwards[at].1;
            } else {
                return value;
            }
        }
    }
}
