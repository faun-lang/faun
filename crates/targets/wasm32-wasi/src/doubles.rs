//! Which pairs of words a body holds as one `f64` local. Enter through
//! [`Doubles::of`].
//!
//! A binary64 pattern is two words here, the low one first, and a float
//! routine is passed and returns it so. Joining the words before each
//! operation and taking the result apart after cost some 26 instructions
//! where the operation is one. A routine's result is held whole instead,
//! and so is a pair that a loop or an `if` hands on between routines. A
//! word of a held pair is taken out of it where something else reads it.

use faun_core::ir::{Exit, Function, Op, Program, RegionId, ValueId};
use faun_core::platform::WideFloat;

/// The other word of a held pair.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Half {
    Low { high: ValueId },
    High { low: ValueId },
}

pub(crate) struct Doubles {
    halves: Vec<Option<Half>>,
}

#[derive(Clone, Copy)]
struct Pair {
    low: ValueId,
    high: ValueId,
}

/// Values moved to the values a region or an instruction defines.
#[derive(Clone, Copy)]
struct Transfer<'a> {
    sources: &'a [ValueId],
    destinations: &'a [ValueId],
}

/// Where the exits of a region go.
#[derive(Clone, Copy, Default)]
struct Enclosing<'a> {
    if_results: &'a [ValueId],
    loop_params: &'a [ValueId],
    loop_results: &'a [ValueId],
}

struct Found<'a> {
    program: &'a Program,
    transfers: Vec<Transfer<'a>>,
    /// Pairs a float routine is passed.
    passed: Vec<Pair>,
    /// Pairs a float routine returns.
    returned: Vec<Pair>,
    /// For each value a transfer defines, the value defined after it.
    next: Vec<Option<ValueId>>,
}

impl Doubles {
    pub(crate) fn of(program: &Program) -> Self {
        let mut found = Found {
            program,
            transfers: Vec::new(),
            passed: Vec::new(),
            returned: Vec::new(),
            next: vec![None; program.values_count()],
        };
        for body in program.functions().iter().filter_map(Function::body) {
            found.region(body, Enclosing::default());
        }
        let mut doubles = Self {
            halves: vec![None; program.values_count()],
        };
        for &pair in &found.returned {
            doubles.hold(pair);
        }
        for &pair in &found.passed {
            if found.defines(pair) {
                doubles.hold(pair);
            }
        }
        // A pair moved to or from a held pair is held too, so that a loop
        // carries a pattern whole.
        while found.transfers.iter().any(|&t| doubles.spread(&found, t)) {}
        doubles
    }

    pub(crate) fn half(&self, value: ValueId) -> Option<Half> {
        self.halves[value.index()]
    }

    fn holds(&self, Pair { low, high }: Pair) -> bool {
        self.half(low) == Some(Half::Low { high })
    }

    /// Whether the pair was not held and now is. A word is in one pair.
    fn hold(&mut self, Pair { low, high }: Pair) -> bool {
        if low == high || self.half(low).is_some() || self.half(high).is_some() {
            return false;
        }
        self.halves[low.index()] = Some(Half::Low { high });
        self.halves[high.index()] = Some(Half::High { low });
        true
    }

    fn spread(&mut self, found: &Found<'_>, transfer: Transfer<'_>) -> bool {
        let sources = transfer.sources.windows(2);
        let destinations = transfer.destinations.windows(2);
        let mut changed = false;
        for (source, destination) in sources.zip(destinations) {
            let source = Pair {
                low: source[0],
                high: source[1],
            };
            let destination = Pair {
                low: destination[0],
                high: destination[1],
            };
            if self.holds(destination) && found.defines(source) {
                changed |= self.hold(source);
            }
            if self.holds(source) {
                changed |= self.hold(destination);
            }
        }
        changed
    }
}

impl<'a> Found<'a> {
    /// Whether a transfer defines the two side by side, so that every move
    /// to one moves to the other.
    fn defines(&self, Pair { low, high }: Pair) -> bool {
        self.next[low.index()] == Some(high)
    }

    fn define(&mut self, destinations: &[ValueId]) {
        for pair in destinations.windows(2) {
            self.next[pair[0].index()] = Some(pair[1]);
        }
    }

    fn region(&mut self, region: RegionId, enclosing: Enclosing<'a>) {
        let program = self.program;
        for (op, results) in program.walk(region) {
            self.instruction(op, results, enclosing);
        }
        let Some(terminator) = program.region(region).terminator else {
            return;
        };
        let destinations = match terminator.exit {
            Exit::Yield => enclosing.if_results,
            Exit::Continue => enclosing.loop_params,
            Exit::Break => enclosing.loop_results,
            Exit::Return => return,
        };
        self.transfers.push(Transfer {
            sources: program.values(terminator.values),
            destinations,
        });
    }

    fn instruction(&mut self, op: &Op, results: &'a [ValueId], enclosing: Enclosing<'a>) {
        let program = self.program;
        match *op {
            Op::Call { function, args } => {
                let symbol = program.function(function).external();
                let float = symbol.and_then(|symbol| WideFloat::named(program.name(symbol)));
                self.float(float, program.values(args), results);
            }
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                self.define(results);
                let inside = Enclosing {
                    if_results: results,
                    ..enclosing
                };
                self.region(then_region, inside);
                self.region(else_region, inside);
            }
            Op::Loop { initial, body } => {
                let params = program.values(program.region(body).params);
                self.define(params);
                self.define(results);
                self.transfers.push(Transfer {
                    sources: program.values(initial),
                    destinations: params,
                });
                let inside = Enclosing {
                    loop_params: params,
                    loop_results: results,
                    ..enclosing
                };
                self.region(body, inside);
            }
            _ => {}
        }
    }

    fn float(&mut self, float: Option<WideFloat>, args: &[ValueId], results: &[ValueId]) {
        let Some(float) = float else {
            return;
        };
        self.passed.extend(args.chunks_exact(2).map(|pair| Pair {
            low: pair[0],
            high: pair[1],
        }));
        if let (WideFloat::Operation(_), &[low, high]) = (float, results) {
            self.returned.push(Pair { low, high });
        }
    }
}
