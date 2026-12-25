//! Records what each function does with storage and which source line it is
//! for. Reports that are organized by source definition are built from this.

use std::collections::BTreeSet;

use barb::places::{PlaceId, Places};

use super::begun::Lists;
use super::{FunctionReport, Report, StorageSite};
use crate::ir::uniqueness::Unique;
use crate::ir::{Class, Exit, FunctionId, Op, Passing, Program, Range, Returns, ValueId};

/// One thing a machine function does with storage.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Action {
    /// The place in the source that the action is for, or `None` if a pass lost
    /// it.
    pub at: Option<PlaceId>,
    pub kind: ActionKind,
    /// The places where the function made the lists that it changes or gives
    /// away. This is empty if one of those lists may have been given to the
    /// function.
    pub begun: BTreeSet<Option<PlaceId>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ActionKind {
    /// An operation on a buffer or a cell.
    Site(StorageSite),
    Calls(FunctionId),
    CallsHost,
}

/// A machine parameter that holds all or part of a parameter in the source.
#[derive(Clone, Copy, Debug)]
pub struct Passed {
    /// The position of the source parameter in its definition.
    pub parameter: usize,
    pub held: Held,
}

/// The way that a machine value holds a parameter or a result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Held {
    /// A value without counted storage, or a number. A number has storage of
    /// its own only if it is too large for a word.
    Value,
    Borrowed,
    Owned {
        /// Whether nothing else holds the storage, in any call that the program
        /// makes. This is only found out for lists.
        unshared: bool,
    },
}

/// The facts about one machine function that a report by source needs.
#[derive(Debug, Default)]
pub(super) struct Doing {
    pub(super) written: Option<PlaceId>,
    pub(super) places: BTreeSet<PlaceId>,
    pub(super) actions: BTreeSet<Action>,
    pub(super) passed: Vec<Passed>,
    pub(super) returned: Vec<Held>,
    pub(super) pieces: Vec<usize>,
    pub(super) lists: Lists,
}

impl FunctionReport {
    /// Returns the place of the source definition that the function was
    /// compiled from.
    #[must_use]
    pub const fn written(&self) -> Option<PlaceId> {
        self.doing.written
    }

    /// Returns the places in the source of everything that the function still
    /// contains.
    pub fn places(&self) -> impl Iterator<Item = PlaceId> + '_ {
        self.doing.places.iter().copied()
    }

    pub fn actions(&self) -> impl Iterator<Item = &Action> {
        self.doing.actions.iter()
    }

    #[must_use]
    pub fn passed(&self) -> &[Passed] {
        &self.doing.passed
    }

    /// Returns how each machine value of the function's result is held.
    #[must_use]
    pub fn returned(&self) -> &[Held] {
        &self.doing.returned
    }

    /// Returns the source parameters that the whole result is a part of, such
    /// as the list that a returned slice belongs to.
    #[must_use]
    pub fn returns_part_of(&self) -> &[usize] {
        &self.doing.pieces
    }
}

impl Report {
    /// Returns the program's functions, in the order of the IDs in
    /// [`ActionKind::Calls`].
    #[must_use]
    pub fn functions(&self) -> &[FunctionReport] {
        &self.functions
    }

    #[must_use]
    pub const fn places(&self) -> &Places {
        &self.places
    }

    pub(in crate::ir) fn describe_passing(&mut self, program: &Program) {
        self.places = program.places().clone();
        for (id, function) in program.functions.iter_enumerated() {
            let doing = &mut self.functions[id.index()].doing;
            doing.written = function.written;
            let classes = program.signature(function.params).iter();
            let parameters = &program.parameters[function.parameters.range()];
            doing.passed = classes
                .zip(parameters)
                .filter_map(|(&class, parameter)| {
                    Some(Passed {
                        parameter: parameter.written?,
                        held: held(class, parameter.passing),
                    })
                })
                .collect();
            if let Returns::Values(classes) = function.returns {
                let classes = program.signature(classes).iter();
                doing.returned = classes
                    .map(|&class| held(class, Some(Passing::Owned)))
                    .collect();
            }
            if let Some(body) = function.body() {
                let written = program.walk_within(body);
                doing.places = written
                    .filter_map(|(op, results)| program.written_at(*op, results))
                    .collect();
            }
        }
        self.describe_calls(program);
    }

    pub(in crate::ir) fn note_unshared(&mut self, program: &Program, unique: &Unique) {
        for (id, function) in program.functions.iter_enumerated() {
            let doing = &mut self.functions[id.index()].doing;
            let Some(body) = function.body() else {
                continue;
            };
            let params = program.values(program.region(body).params);
            let parameters = &program.parameters[function.parameters.range()];
            let written = params.iter().zip(parameters);
            let written = written.filter(|(_, parameter)| parameter.written.is_some());
            for ((param, _), passed) in written.zip(&mut doing.passed) {
                if let Held::Owned { unshared } = &mut passed.held {
                    *unshared = unique.unshared.contains(param);
                }
            }
            let Returns::Values(classes) = function.returns else {
                continue;
            };
            let classes = program.signature(classes).iter();
            for (place, (class, held)) in classes.zip(&mut doing.returned).enumerate() {
                if let (Class::Buffer(_), Held::Owned { unshared }) = (class, held) {
                    *unshared = !unique.shared_results.contains(&(id, place));
                }
            }
        }
    }

    /// Records each function's calls to the host and to other functions.
    ///
    /// Calls to the runtime's routines are not recorded, because the operation
    /// that needs the routine already is. Arithmetic on numbers too large for a
    /// word is left out.
    fn describe_calls(&mut self, program: &Program) {
        for (function, report) in program.functions().iter().zip(&mut self.functions) {
            let Some(body) = function.body() else {
                continue;
            };
            let lists = Lists::of(program, body);
            let calls = program.every(body).filter_map(|op| match *op {
                Op::Call { function, args, at } => Some((function, args, at.0)),
                _ => None,
            });
            let exits = program.exits_within(body);
            let tails = exits.filter_map(|terminator| match terminator.exit {
                Exit::TailCall(function) => Some((function, terminator.values, terminator.at.0)),
                _ => None,
            });
            for (callee, args, at) in calls.chain(tails) {
                if let Some(kind) = kind(program, callee) {
                    let taken = taken(program, callee, args);
                    let begun = lists.begun(&taken, at);
                    report.doing.actions.insert(Action { at, kind, begun });
                }
            }
            report.doing.lists = lists;
        }
    }
}

/// Returns the kind of action that a call of `callee` is. A call that ends the
/// program returns `None`, because the program uses no storage after it.
fn kind(program: &Program, callee: FunctionId) -> Option<ActionKind> {
    let function = program.function(callee);
    if function.external().is_none() {
        return Some(ActionKind::Calls(callee));
    }
    let returns = !matches!(function.returns, Returns::Never);
    returns.then_some(ActionKind::CallsHost)
}

/// Returns the arguments that `callee` takes ownership of.
fn taken(program: &Program, callee: FunctionId, args: Range) -> Vec<ValueId> {
    let parameters = &program.parameters[program.function(callee).parameters.range()];
    let args = program.values(args).iter().zip(parameters);
    args.filter(|(_, parameter)| parameter.passing == Some(Passing::Owned))
        .map(|(&value, _)| value)
        .collect()
}

const fn held(class: Class, passing: Option<Passing>) -> Held {
    match (class, passing) {
        (Class::Cell(_) | Class::Buffer(_), Some(Passing::Owned)) => {
            Held::Owned { unshared: false }
        }
        (Class::Cell(_) | Class::Buffer(_), _) => Held::Borrowed,
        _ => Held::Value,
    }
}
