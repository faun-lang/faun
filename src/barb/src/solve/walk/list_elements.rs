use std::rc::Rc;

use crate::Bounds;
use crate::facts::SequenceOperation;
use crate::list_elements::Elements;
use crate::numeric::{Arm, Built, ConstructorBounds, Field, Test, Var};

use super::{Defined, FunctionWalk, Record};

impl FunctionWalk<'_> {
    pub(super) fn constant_record(
        &self,
        expr: usize,
        record: Option<&ConstructorBounds>,
    ) -> Option<Rc<Record>> {
        let elements = self
            .numeric
            .list_elements
            .constants
            .get(expr)
            .and_then(Option::as_ref);
        Some(Rc::new(match elements {
            Some(Elements::List(bounds)) => Record::list(*bounds),
            Some(Elements::Fields(fields)) => {
                let r = record?;
                Record::of_fields(r.ctor, r.fields.clone(), fields.clone())
            }
            None => {
                let r = record?;
                let mut result = Record::of(r.ctor, r.fields.clone());
                result.set_payload(r.payload);
                result
            }
        }))
    }

    pub(super) fn built_record(&self, ctor: usize, built: &Built, args: &[Var]) -> Record {
        let Some(&Some(item)) = self.numeric.list_elements.constructors.get(ctor) else {
            let mut record = self.record_with_fields(ctor, args.iter().copied());
            if matches!(built, Built::Wrap) {
                record.elements = self.elements(args[0]);
            }
            return record;
        };
        let elements = match built {
            Built::Empty => Some(Bounds::NOTHING),
            Built::Push(rest) => self
                .elements_or_empty(args[*rest])
                .map(|bounds| bounds.or(self.state.values[args[item]])),
            _ => None,
        };
        let mut record = Record::of(
            ctor,
            args.iter().map(|&arg| self.state.values[arg]).collect(),
        );
        record.elements = elements;
        record
    }

    pub(super) fn record_with_fields(
        &self,
        ctor: usize,
        mut args: impl ExactSizeIterator<Item = Var> + Clone,
    ) -> Record {
        let fields = args.clone().map(|arg| self.state.values[arg]).collect();
        if args.clone().any(|arg| self.elements(arg).is_some()) {
            let elements = args.map(|arg| self.elements(arg)).collect();
            Record::of_fields(ctor, fields, elements)
        } else {
            let mut record = Record::of(ctor, fields);
            if args.len() == 1
                && let Some(arg) = args.next()
                && let Some(inner) = &self.records[arg]
            {
                record.set_payload(inner.unary());
            }
            record
        }
    }

    pub(super) fn tracks_list_result(&self, callee: usize) -> bool {
        self.numeric
            .list_elements
            .results
            .get(callee)
            .copied()
            .unwrap_or_default()
    }

    pub(super) fn sequence_elements(&mut self, callee: usize, op: SequenceOperation, args: &[Var]) {
        if !self.tracks_list_result(callee) {
            return;
        }
        let pushed = match op {
            SequenceOperation::Append => Some(self.state.values[args[1]]),
            SequenceOperation::Replace => Some(self.state.values[args[2]]),
            SequenceOperation::ReverseOnto | SequenceOperation::Prepend => {
                self.elements_or_empty(args[1])
            }
            SequenceOperation::Take | SequenceOperation::Drop => Some(Bounds::NOTHING),
            SequenceOperation::Length => None,
        };
        if let Some((left, right)) = self.elements_or_empty(args[0]).zip(pushed) {
            self.result_record = Some(Rc::new(Record::list(left.or(right))));
        }
    }

    pub(super) fn destructured_record(
        &self,
        on: Var,
        arm: &Arm,
        at: usize,
        field: Field,
        record: Option<&Record>,
    ) -> Option<Rc<Record>> {
        let elements = match field {
            Field::Slot { .. } => {
                if let Some(inner) = record?.payload(arm.ctor) {
                    return Some(inner);
                }
                record?.field_elements(arm.ctor, at)
            }
            Field::Rest | Field::Whole => self.elements(on),
        };
        elements.map(|bounds| Rc::new(Record::list(bounds)))
    }

    pub(super) fn remember_list(&mut self, on: Var, arm: &Arm, level: usize) {
        if let Test::Step(rest) = arm.test
            && self
                .numeric
                .list_elements
                .constructors
                .get(arm.ctor)
                .is_some_and(Option::is_some)
        {
            self.defined[level + rest] = Some(Defined::Rest(on));
            let item = 1 - rest;
            if let Field::Slot { slot, .. } = arm.fields[item].field {
                self.defined[level + item] = Some(Defined::Element(slot));
            }
        }
    }

    pub(super) fn slot_bounds(&mut self, on: Var, arm: &Arm, at: usize, slot: usize) -> Bounds {
        self.reads.slots.push(slot);
        let global = self.fields[slot].unwrap_or(Bounds::NOTHING);
        self.bound_element(on, arm, at)
            .map_or(global, |local| global.and(local))
    }

    fn bound_element(&self, on: Var, arm: &Arm, at: usize) -> Option<Bounds> {
        let item = self
            .numeric
            .list_elements
            .constructors
            .get(arm.ctor)
            .copied()
            .flatten()?;
        (matches!(arm.test, Test::Step(_)) && item == at)
            .then(|| self.elements(on))
            .flatten()
    }

    pub(super) fn elements(&self, local: Var) -> Option<Bounds> {
        self.records[local].as_ref()?.elements
    }

    fn elements_or_empty(&self, local: Var) -> Option<Bounds> {
        if self.state.values[local].high == Some(0) {
            Some(Bounds::NOTHING)
        } else {
            self.elements(local)
        }
    }
}

impl super::CallInputs {
    pub(super) fn set_elements(&mut self, at: usize, elements: Bounds) {
        if self.records.len() <= at {
            self.records.resize(at + 1, None);
        }
        self.records[at] = Some(Rc::new(Record::list(elements)));
    }
}
