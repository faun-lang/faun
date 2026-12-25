use super::{Builder, Class, Op, Packed, PackedField, Pass, Payload, RegionId, ValueId};
use crate::ir::{BufferSlice, FunctionId, Relation, reuse::Map};

struct Walk<'a> {
    map: &'a Map,
    input: BufferSlice,
    unique: ValueId,
    private: bool,
    deferred: Vec<Option<ValueId>>,
}

impl<'a> Walk<'a> {
    fn new(
        map: &'a Map,
        input: BufferSlice,
        unique: ValueId,
        private: bool,
        packed: &Packed,
    ) -> Self {
        let written = |index| {
            packed
                .units
                .iter()
                .any(|unit| unit.contains(index) && !unit.all(|leaf| map.unchanged[leaf]))
        };
        let deferred = map
            .fallback_reads
            .iter()
            .enumerate()
            .map(|(index, &read)| read.filter(|_| !written(index)))
            .collect();
        Self {
            map,
            input,
            unique,
            private,
            deferred,
        }
    }
}

impl Pass<'_> {
    pub(super) fn reusable_map(&self, id: FunctionId) -> Option<&Map> {
        let map = self.reuse.maps.get(&id)?;
        self.owned[id.index()][0].then_some(map)
    }

    pub(super) fn map(&self, b: &mut Builder, body: RegionId, params: &[ValueId], map: &Map) {
        let source = self.source;
        let old = source.values(source.region(body).params);
        for (&old, &new) in old.iter().zip(params) {
            self.mapped(old, new);
        }
        let input = BufferSlice::read(params);
        let zero = b.constant(Class::Word, 0);
        let empty = b.compare(Relation::Equal, input.len, zero);
        let private = map.private(source, &self.owned);
        let mut outputs = map.outputs(params);
        // An empty list keeps its buffer, even if the buffer has storage. If
        // the buffer is private, the function always returns the buffer, start
        // and length that it was given. A caller that stores the result in the
        // parent then only has to write the other fields that changed.
        if private {
            let end = outputs.len();
            outputs[end - 3..].copy_from_slice(&params[..3]);
        }
        b.exit_if(empty, |b| {
            if !private {
                self.release_value(b, old[0]);
            }
            b.ret(&outputs);
        });
        let unique = if private {
            b.constant(Class::Word, 1)
        } else {
            Self::held_once(b, input.buffer)
        };
        let walk = Walk::new(map, input, unique, private, self.shapes.packed(map.shape));
        let classes: Vec<_> = outputs.iter().map(|&v| b.class(v)).collect();
        let result = b.loop_(params, &classes, |b, state| {
            self.map_round(b, &walk, state);
        });
        b.unless(unique, |b| self.release_value(b, old[0]));
        b.ret(&result);
    }

    fn map_round(&self, b: &mut Builder, walk: &Walk, state: &[ValueId]) {
        let original = self
            .source
            .values(self.source.region(walk.map.round).params);
        for (&old, &new) in original.iter().zip(state) {
            self.mapped(old, new);
        }
        let zero = b.constant(Class::Word, 0);
        let done = b.compare(Relation::Equal, state[2], zero);
        b.exit_if(done, |b| b.break_(&walk.map.outputs(state)));
        let packed = self.shapes.packed(walk.map.shape);
        let form = self.list_form(original[0]);
        let address = form.read(b, state[0], packed, state[1], self.word_bits());
        self.map_step(b, walk, Payload::new(address, 0));
    }

    fn map_step(&self, b: &mut Builder, walk: &Walk, slot: Payload) {
        let map = walk.map;
        let packed = self.shapes.packed(map.shape);
        for (op, results) in self.source.walk(map.step) {
            let fresh = match *op {
                Op::BufferField { index, .. }
                    if walk.deferred[usize::try_from(index).expect("checked leaf index")]
                        .is_some() =>
                {
                    continue;
                }
                Op::BufferField { index, .. } => {
                    let field = PackedField {
                        layout: packed,
                        index,
                    };
                    vec![self.load_leaf(b, results[0], slot, field)]
                }
                Op::Claim { value } if value == map.child || map.retained.contains(&value) => {
                    continue;
                }
                Op::Call { args, function, .. }
                    if self.source.values(args).first() == Some(&map.child) =>
                {
                    self.map_child(b, walk, function, self.source.values(args), results)
                }
                Op::BufferAppend { operands, .. } => {
                    self.map_write(b, walk, slot, operands, results)
                }
                _ => self.op(b, *op, results),
            };
            for (&old, new) in results.iter().zip(fresh) {
                self.mapped(old, new);
            }
        }
        let end = self
            .source
            .region(map.step)
            .terminator
            .expect("a map step continues");
        self.exit(b, map.step, end);
    }

    // If the child is empty, the result is the initial fold state and an empty
    // list. Returning it here avoids passing all the captured values to a
    // recursive call.
    fn map_child(
        &self,
        b: &mut Builder,
        walk: &Walk,
        function: FunctionId,
        args: &[ValueId],
        results: &[ValueId],
    ) -> Vec<ValueId> {
        // Only the shared empty buffer is handled here, because it has no
        // claim. Any other empty list goes through the call, which releases its
        // buffer.
        let vacant = self.shapes.empty(b, walk.map.shape);
        let empty = b.compare(Relation::Equal, self.value(args[0]), vacant);
        let classes: Vec<_> = results
            .iter()
            .map(|&v| super::representation(self.source.class(v)))
            .collect();
        b.if_(
            empty,
            &classes,
            |b| {
                let values: Vec<_> = walk
                    .map
                    .outputs(args)
                    .into_iter()
                    .map(|v| self.value(v))
                    .collect();
                b.yield_(&values);
            },
            |b| {
                self.claim_child_for_copy(b, walk);
                let values = self.call(b, function, args, results);
                b.yield_(&values);
            },
        )
    }

    fn claim_child_for_copy(&self, b: &mut Builder, walk: &Walk) {
        // If the slot is unshared, its claim is passed to the call, and the
        // result is stored in its place. Otherwise the child needs another
        // claim.
        let child = walk.map.child;
        b.unless(walk.unique, |b| {
            self.retained(b, self.source.class(child), child);
        });
    }

    fn map_write(
        &self,
        b: &mut Builder,
        walk: &Walk,
        slot: Payload,
        operands: crate::ir::Range,
        results: &[ValueId],
    ) -> Vec<ValueId> {
        let map = walk.map;
        let packed = self.shapes.packed(map.shape);
        let old = self.source.values(operands);
        b.if_(
            walk.unique,
            &[Class::Address, Class::Word],
            |b| {
                let units = packed.units.iter().filter(|unit| {
                    !unit.all(|leaf| map.unchanged[leaf] || walk.private && leaf < 3)
                });
                Self::store_units(b, slot, units, |index| self.value(old[3 + index]));
                b.yield_(&[walk.input.buffer, walk.input.start]);
            },
            |b| {
                self.map_read_deferred(b, walk, slot);
                for &value in &map.retained {
                    self.retained(b, self.source.class(value), value);
                }
                let saved = self.reload_unchanged(b, walk, slot, &old[3..]);
                let appended = self.op(
                    b,
                    Op::BufferAppend {
                        operands,
                        shape: map.shape,
                    },
                    results,
                );
                for (value, previous) in saved.into_iter().rev() {
                    self.values[value.index()].set(Some(previous));
                }
                b.yield_(&appended);
            },
        )
    }

    // Loads unchanged numbers from the old element again before it is copied.
    // They may be needed before the recursive call and then only for the copy,
    // so loading them again is cheaper than keeping them in registers across
    // every call. This path runs only if the buffer is shared, so nothing has
    // overwritten the old element.
    fn reload_unchanged(
        &self,
        b: &mut Builder,
        walk: &Walk,
        slot: Payload,
        fields: &[ValueId],
    ) -> Vec<(ValueId, ValueId)> {
        let layout = self.shapes.packed(walk.map.shape);
        let mut saved = Vec::new();
        for (at, &value) in fields.iter().enumerate().skip(3) {
            if walk.map.unchanged[at]
                && walk.deferred[at].is_none()
                && self.source.class(value).is_number()
            {
                let index = u32::try_from(at).expect("checked leaf index");
                let loaded = self.load_leaf(b, value, slot, PackedField { layout, index });
                let previous = self.values[value.index()]
                    .replace(Some(loaded))
                    .expect("a mapped field");
                saved.push((value, previous));
            }
        }
        saved
    }

    fn map_read_deferred(&self, b: &mut Builder, walk: &Walk, slot: Payload) {
        let layout = self.shapes.packed(walk.map.shape);
        for (index, &value) in walk.deferred.iter().enumerate() {
            if let Some(value) = value {
                let index = u32::try_from(index).expect("checked leaf index");
                let loaded = self.load_leaf(b, value, slot, PackedField { layout, index });
                self.mapped(value, loaded);
            }
        }
    }
}
