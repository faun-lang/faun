//! A loop may walk a borrowed byte address while its buffer stays live.

use std::cell::RefCell;

use rustc_hash::FxHashSet;

use super::{Binary, Class, Exit, Op, Program, RegionId, ShapeId, Shapes, ValueId};

#[derive(Default)]
pub(super) struct Cursors {
    reads: RefCell<FxHashSet<ValueId>>,
}

pub(super) struct Cursor {
    pub(super) buffer: Buffer,
    pub(super) start: usize,
    pub(super) shape: ShapeId,
}

pub(super) enum Buffer {
    Carried(usize),
    Captured(ValueId),
}

impl Cursors {
    pub(super) fn reads_at_cursor(&self, field: ValueId) -> bool {
        self.reads.borrow().contains(&field)
    }

    pub(super) fn plan(&self, program: &Program, body: RegionId, shapes: &Shapes) -> Vec<Cursor> {
        let params = program.values(program.region(body).params);
        let starts: FxHashSet<_> = program
            .every(body)
            .filter_map(|op| match *op {
                Op::BufferField {
                    start,
                    shape,
                    index: 0,
                    ..
                } if shapes.packed(shape).size == 1 => Some(start),
                _ => None,
            })
            .collect();
        params
            .iter()
            .enumerate()
            .filter(|&(_, &value)| program.class(value) == Class::Word && starts.contains(&value))
            .filter_map(|(start, &value)| {
                let mut walk = Walk::new(start, value);
                walk.region(program, body, shapes)?;
                let Read { buffer, shape } = walk.read?;
                let buffer = match params.iter().position(|&param| param == buffer) {
                    Some(at) if walk.edges.iter().all(|edge| edge[at] == buffer) => {
                        Buffer::Carried(at)
                    }
                    Some(_) => return None,
                    None if defined_inside(program, body, buffer) => return None,
                    None => Buffer::Captured(buffer),
                };
                self.reads.borrow_mut().extend(walk.fields);
                Some(Cursor {
                    buffer,
                    start,
                    shape,
                })
            })
            .collect()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Read {
    buffer: ValueId,
    shape: ShapeId,
}

struct Walk<'a> {
    start: usize,
    offsets: FxHashSet<ValueId>,
    fields: Vec<ValueId>,
    read: Option<Read>,
    edges: Vec<&'a [ValueId]>,
    other_uses: FxHashSet<ValueId>,
}

impl<'a> Walk<'a> {
    fn new(start: usize, offset: ValueId) -> Self {
        Self {
            start,
            offsets: FxHashSet::from_iter([offset]),
            fields: Vec::new(),
            read: None,
            edges: Vec::new(),
            other_uses: FxHashSet::default(),
        }
    }

    fn region(&mut self, program: &'a Program, region: RegionId, shapes: &Shapes) -> Option<()> {
        for (op, output) in program.walk(region) {
            match *op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    self.other_uses.insert(condition);
                    self.region(program, then_region, shapes)?;
                    self.region(program, else_region, shapes)?;
                }
                Op::Loop { .. } => return None,
                _ => self.operation(program, op, output, shapes)?,
            }
        }
        self.exit(program, region)?;
        let safe = self.offsets.is_disjoint(&self.other_uses)
            && self
                .read
                .is_none_or(|read| !self.other_uses.contains(&read.buffer));
        safe.then_some(())
    }

    fn operation(
        &mut self,
        program: &Program,
        op: &Op,
        output: &[ValueId],
        shapes: &Shapes,
    ) -> Option<()> {
        match *op {
            Op::BufferField {
                buffer,
                start,
                shape,
                index: 0,
            } if self.offsets.contains(&start) && shapes.packed(shape).size == 1 => {
                let read = Read { buffer, shape };
                if self.read.is_some_and(|old| old != read) {
                    return None;
                }
                self.read = Some(read);
                self.fields.push(output[0]);
            }
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } if self.offsets.contains(&left) && program.class(output[0]) == Class::Word => {
                self.other_uses.insert(right);
                self.offsets.insert(output[0]);
            }
            Op::Keep { .. } => {}
            _ => self.other_uses.extend(program.operands(op)),
        }
        Some(())
    }

    fn exit(&mut self, program: &'a Program, region: RegionId) -> Option<()> {
        let Some(exit) = program.region(region).terminator else {
            return Some(());
        };
        let values = program.values(exit.values);
        if exit.exit != Exit::Continue {
            self.other_uses.extend(values);
            return Some(());
        }
        self.offsets.contains(&values[self.start]).then_some(())?;
        if values
            .iter()
            .enumerate()
            .any(|(at, value)| at != self.start && self.offsets.contains(value))
        {
            return None;
        }
        self.edges.push(values);
        Some(())
    }
}

fn defined_inside(program: &Program, body: RegionId, buffer: ValueId) -> bool {
    program
        .walk_within(body)
        .any(|(_, output)| output.contains(&buffer))
}
