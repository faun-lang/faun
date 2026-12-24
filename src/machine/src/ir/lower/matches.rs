use super::{
    Binary, BufferPosition, Callee, Carried, Class, Fact, LoweredValue, Lowering, Relation,
    ReturnValue, Storage, TagArm, ValueId, reachable, tag_plan, uninhabited, widest, width,
    yielded,
};
use crate::ir::Builder;
use std::cell::RefCell;

use super::ranges::{Leaf, Search, Segment};

struct RangeArm {
    segment: Segment,
    result: ReturnValue<Carried>,
}

/// The locals around a match, which its arms take turns to extend.
struct Scope<'a>(RefCell<Bound<'a>>);

struct Bound<'a> {
    locals: &'a mut Vec<Option<LoweredValue>>,
    statics: &'a mut Vec<Option<Fact>>,
}

impl<'a> Scope<'a> {
    const fn new(
        locals: &'a mut Vec<Option<LoweredValue>>,
        statics: &'a mut Vec<Option<Fact>>,
    ) -> Self {
        Self(RefCell::new(Bound { locals, statics }))
    }

    /// Lower one arm, and take what it bound out of scope.
    fn enter<T>(
        &self,
        lower: impl FnOnce(&mut Vec<Option<LoweredValue>>, &mut Vec<Option<Fact>>) -> T,
    ) -> T {
        let Bound { locals, statics } = &mut *self.0.borrow_mut();
        let level = locals.len();
        let lowered = lower(locals, statics);
        locals.truncate(level);
        statics.truncate(level);
        lowered
    }

    fn carried(&self, b: &Builder<'_>) -> Vec<Option<Carried>> {
        let bound = self.0.borrow();
        let carried = |value: &LoweredValue| value.carried(b);
        let locals = bound.locals.iter();
        locals.map(|value| value.as_ref().map(carried)).collect()
    }
}

impl Lowering<'_> {
    fn widest(
        &self,
        lowered: ReturnValue<Carried>,
        other: ReturnValue<Carried>,
    ) -> ReturnValue<Carried> {
        widest(self.arithmetic(), lowered, other)
    }

    /// Matching a number asks whether it is zero; the other arm counts the
    /// scrutinee back down to what it wraps.
    #[expect(
        clippy::too_many_lines,
        reason = "shape dispatch keeps natural, scalar-tag, and cell matches visibly distinct"
    )]
    pub(super) fn branch(
        &self,
        b: &mut Builder,
        scrutinee: Option<&LoweredValue>,
        arms: barb::Range,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
        bounds: barb::Bounds,
    ) -> ReturnValue<LoweredValue> {
        let scope = &Scope::new(locals, statics);
        let all_arms = arms;
        let mut arms = reachable(self.barb, arms, bounds);
        let Some(first) = arms.next() else {
            return ReturnValue::Never;
        };
        let Some(second) = arms.next() else {
            return self.only_arm(b, scrutinee, &first, scope);
        };
        let owner = self.barb.ctor(first.ctor).owner;
        let scrutinee = scrutinee.expect("a tested value is carried");
        if self.word_bytes >= 4
            && let Some(tag) = self.known_tag(b, scrutinee, owner)
            && let Some(arm) = self
                .barb
                .arms(all_arms)
                .iter()
                .find(|arm| u64::from(self.barb.tag(arm.ctor)) == tag)
        {
            return self.only_arm(b, Some(scrutinee), arm, scope);
        }
        if self.is_sequence(owner) {
            return self.sequence_branch(b, scrutinee, [first, second], scope);
        }
        let is_destructured = matches!(
            self.carries[owner.index()],
            Storage::Cell(_) | Storage::Tagged(_) | Storage::Signed(_)
        );
        if is_destructured {
            let planned = {
                let mut carried = scope.carried(b);
                let base = carried.len();
                tag_plan(
                    self.arithmetic(),
                    [first, second].into_iter().chain(arms),
                    |arm| {
                        carried.extend(self.fields_carried(arm.ctor));
                        let result = self.body_result(arm.body, &mut carried);
                        carried.truncate(base);
                        result
                    },
                )
            };
            // A cell says which it is where it lies; a tagged union says it
            // in its first leaf, or that leaf's top bit.
            let tag = match (scrutinee, self.carries[owner.index()]) {
                (LoweredValue::One(cell), _) => b.cell_tag(*cell),
                (LoweredValue::Flat { values, .. }, Storage::Signed(_)) => {
                    self.signed_tag(b, values[0])
                }
                (LoweredValue::Flat { values, .. }, _) => values[0],
            };
            return self.cell_tags(b, scrutinee, tag, &planned, scope);
        }
        // More than one arm means the value says which, so it is held, and
        // held in one value: a product is held flat, and it has one arm.
        let scrutinee = scrutinee.one();
        // A number is the one thing left that is held as a scalar and still
        // has two arms: which constructor it is, is whether it is zero.
        // This asks the classifier representation selection asks, not the
        // one the constant codec asks, which answers about encodings.
        if let barb::TypeShape::Natural { empty: nil, .. } = barb::type_shape(self.barb, owner) {
            // A number has exactly these two arms, whatever their tags.
            let (empty, counted) = if first.ctor == nil {
                (first, second)
            } else {
                (second, first)
            };
            return self.natural_branch(b, scrutinee, &empty, &counted, scope);
        }
        let arms = {
            let mut carried = scope.carried(b);
            let arms = self.with_default([first, second].into_iter().chain(arms).collect());
            tag_plan(self.arithmetic(), arms.into_iter(), |arm| {
                self.body_result(arm.body, &mut carried)
            })
        };
        let class = b.class(scrutinee);
        self.tags(b, scrutinee, class, &arms, scope)
    }

    fn known_tag(
        &self,
        b: &Builder<'_>,
        scrutinee: &LoweredValue,
        owner: barb::TypeId,
    ) -> Option<u64> {
        match (barb::type_shape(self.barb, owner), scrutinee) {
            (barb::TypeShape::Enumeration, LoweredValue::One(tag)) => b.known_number(*tag),
            (barb::TypeShape::Sum, LoweredValue::Flat { values, .. }) => {
                let known = b.known_number(values[0]);
                match self.carries[owner.index()] {
                    Storage::Tagged(_) => known,
                    Storage::Signed(_) => known.map(|word| self.known_signed_tag(word)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Matching a sequence asks whether it is empty, which its length says;
    /// the other arm reads the first element where the buffer holds it.
    fn sequence_branch(
        &self,
        b: &mut Builder,
        scrutinee: &LoweredValue,
        arms: [barb::Arm; 2],
        scope: &Scope<'_>,
    ) -> ReturnValue<LoweredValue> {
        let result = {
            let mut carried = scope.carried(b);
            let base = carried.len();
            let mut result = ReturnValue::Never;
            for arm in arms {
                carried.extend(self.fields_carried(arm.ctor));
                result = self.widest(result, self.body_result(arm.body, &mut carried));
                carried.truncate(base);
            }
            result
        };
        let owner = self.barb.ctor(arms[0].ctor).owner;
        let barb::TypeShape::Sequence { empty, .. } = barb::type_shape(self.barb, owner) else {
            unreachable!("a sequence's arms belong to a sequence");
        };
        let [nil, step] = if arms[0].ctor == empty {
            [arms[0], arms[1]]
        } else {
            [arms[1], arms[0]]
        };
        let join = self.join(result);
        let len = b.list_length(scrutinee.values());
        let zero = b.constant(Class::Word, 0);
        let is_empty = b.compare(Relation::Equal, len, zero);
        let results = b.if_(
            is_empty,
            &join,
            |b| {
                let result = self.only_arm(b, Some(scrutinee), &nil, scope);
                yielded(b, result, &join);
            },
            |b| {
                let result = self.only_arm(b, Some(scrutinee), &step, scope);
                yielded(b, result, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    fn natural_branch(
        &self,
        b: &mut Builder,
        scrutinee: ValueId,
        empty: &barb::Arm,
        counted: &barb::Arm,
        scope: &Scope<'_>,
    ) -> ReturnValue<LoweredValue> {
        let class = b.class(scrutinee);
        // Both arms answer alike, so whichever of them comes back says what
        // the match holds. An arm that leaves says nothing about it.
        // The counting arm binds what the scrutinee wraps, which holds what
        // the scrutinee holds.
        let result = {
            let mut carried = scope.carried(b);
            let result = self.body_result(empty.body, &mut carried);
            carried.push(Some(Carried::One(class)));
            self.widest(result, self.body_result(counted.body, &mut carried))
        };
        let join = self.join(result);
        let zero = b.constant(class.down_to_zero(), 0);
        let is_zero = b.compare(Relation::Equal, scrutinee, zero);
        let results = b.if_(
            is_zero,
            &join,
            |b| {
                let result =
                    scope.enter(|locals, statics| self.body(b, empty.body, locals, statics));
                yielded(b, result, &join);
            },
            |b| {
                let predecessor = predecessor(b, scrutinee);
                let result = scope.enter(|locals, statics| {
                    locals.push(Some(LoweredValue::One(predecessor)));
                    statics.push(None);
                    self.body(b, counted.body, locals, statics)
                });
                yielded(b, result, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    fn only_arm(
        &self,
        b: &mut Builder,
        scrutinee: Option<&LoweredValue>,
        arm: &barb::Arm,
        scope: &Scope<'_>,
    ) -> ReturnValue<LoweredValue> {
        scope.enter(|locals, statics| {
            let owner = self.barb.ctor(arm.ctor).owner;
            // Only a step that binds something reads the value it steps into,
            // and a type carrying nothing has no such step.
            if let Some(scrutinee) = scrutinee {
                // Ask transparency first, the way construction does. A wrapper
                // around a product is held as that product, so its storage
                // class is the product's -- and taking one apart here would
                // take the product apart a step early.
                if barb::single_field(self.barb, owner).is_some() {
                    locals.push(Some(scrutinee.clone()));
                    statics.push(None);
                } else if self.is_sequence(owner) {
                    self.bind_sequence_fields(b, scrutinee, arm.ctor, locals, statics);
                } else if let Storage::Flat(_) = self.carries[owner.index()] {
                    self.bind_flat_fields(scrutinee.values(), arm.ctor, locals, statics);
                } else if let Storage::Tagged(run) | Storage::Signed(run) =
                    self.carries[owner.index()]
                {
                    let values = scrutinee.values();
                    self.bind_tagged_fields(b, values, arm.ctor, run, locals, statics);
                } else if let Storage::Cell(_) = self.carries[owner.index()] {
                    self.bind_cell_fields(b, scrutinee.one(), arm.ctor, locals, statics);
                } else if let barb::TypeShape::Sequence { push, .. }
                | barb::TypeShape::Natural { push, .. }
                | barb::TypeShape::Spine { push, .. } = barb::type_shape(self.barb, owner)
                    && arm.ctor == push
                {
                    locals.push(Some(LoweredValue::One(predecessor(b, scrutinee.one()))));
                    statics.push(None);
                }
            } else {
                // The arm still binds what its constructor declares, and a
                // constructor of a type carrying nothing declares nothing that
                // is carried either.
                for carried in self.fields_carried(arm.ctor) {
                    locals.push(None);
                    statics.push(None);
                    let message = "a carried field belongs to a carried type";
                    debug_assert!(carried.is_none(), "{message}");
                }
            }
            self.body(b, arm.body, locals, statics)
        })
    }

    /// A step of a sequence binds its element, read from the buffer, and its
    /// rest, which is the same buffer from one element on. An empty one binds
    /// nothing.
    fn bind_sequence_fields(
        &self,
        b: &mut Builder,
        scrutinee: &LoweredValue,
        ctor: barb::CtorId,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) {
        let owner = self.barb.ctor(ctor).owner;
        let barb::TypeShape::Sequence { recursive, .. } = barb::type_shape(self.barb, owner) else {
            unreachable!("a sequence's constructor belongs to a sequence");
        };
        let crate::ir::BufferSlice {
            buffer,
            start: first,
            len,
        } = b.list_slice(scrutinee.values());
        for (at, carried) in self.fields_carried(ctor).enumerate() {
            let field = carried.map(|carried| {
                if at == recursive {
                    let one = b.constant(Class::Word, 1);
                    let later = b.binary(Binary::Add, first, one);
                    // A length is counted in a word, whatever its class
                    // says it can be: the host's count of its arguments
                    // says more.
                    let shorter = b.binary_at(Class::Word, Binary::Sub, len, one);
                    let fields = b.list_form(buffer).pack(buffer, later, shorter);
                    return LoweredValue::of(carried, &fields);
                }
                let shape = self.element_shape(b, ctor, at);
                self.read_field(b, ctor, at, 0, |b, class, leaf| {
                    b.buffer_field(class, shape, BufferPosition::new(buffer, first), leaf)
                })
                .expect("a carried element has leaves")
            });
            locals.push(field);
            statics.push(None);
        }
    }

    /// Taking a flat product apart reads nothing: each field is the run of
    /// its leaves, where construction laid them.
    fn bind_flat_fields(
        &self,
        values: &[ValueId],
        ctor: barb::CtorId,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) {
        let mut rest = values;
        for carried in self.fields_carried(ctor) {
            let field = carried.map(|carried| {
                let (field, after) = rest.split_at(self.classes(&carried).len());
                rest = after;
                LoweredValue::of(carried, field)
            });
            locals.push(field);
            statics.push(None);
        }
        debug_assert!(rest.is_empty(), "every leaf belongs to a field");
    }

    /// Taking a tagged union apart reads each field's leaves from the slots
    /// its constructor laid them in, at the classes the field says: a slot
    /// is as wide as the widest leaf any constructor puts in it.
    fn bind_tagged_fields(
        &self,
        b: &mut Builder,
        values: &[ValueId],
        ctor: barb::CtorId,
        run: barb::Range,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) {
        if self.is_signed(ctor) {
            let field = self.field_carried(ctor, 0).map(|carried| {
                let class = self.classes(&carried)[0];
                let number = self.signed_number(b, ctor, values[0], class);
                LoweredValue::of(carried, &[number])
            });
            locals.push(field);
            statics.push(None);
            return;
        }
        let slots = self.slots(ctor, run);
        let mut slots = slots.iter();
        for carried in self.fields_carried(ctor) {
            let field = carried.map(|carried| {
                let leaves: Vec<_> = self
                    .classes(&carried)
                    .iter()
                    .map(|&class| {
                        let slot = *slots.next().expect("a slot per leaf");
                        Self::keep_local(b, values[slot], class)
                    })
                    .collect();
                LoweredValue::of(carried, &leaves)
            });
            locals.push(field);
            statics.push(None);
        }
    }

    fn bind_cell_fields(
        &self,
        b: &mut Builder,
        scrutinee: ValueId,
        ctor: barb::CtorId,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) {
        let mut index = 0;
        let shape = self.cell_shape(b, ctor);
        for (at, carried) in self.fields_carried(ctor).enumerate() {
            let field = carried.map(|carried| {
                let field = self.read_field(b, ctor, at, index, |b, class, leaf| {
                    b.cell_field(class, shape, scrutinee, leaf)
                });
                let count = if self.stored.field(ctor, at).is_some() {
                    2
                } else {
                    self.classes(&carried).len()
                };
                index += u32::try_from(count).expect("a shape has a few leaves");
                field.expect("a carried field has leaves")
            });
            locals.push(field);
            statics.push(None);
        }
    }

    /// Matching a tag tests each arm in turn, and the last needs no test.
    /// A jump table is left to a target.
    fn tags(
        &self,
        b: &mut Builder,
        scrutinee: ValueId,
        class: Class,
        arms: &[TagArm],
        scope: &Scope<'_>,
    ) -> ReturnValue<LoweredValue> {
        let (
            TagArm {
                arm,
                suffix: result,
                ..
            },
            rest,
        ) = arms.split_first().expect("an arm to match");
        if rest.is_empty() {
            return scope.enter(|locals, statics| self.body(b, arm.body, locals, statics));
        }
        if self.has_arm_per_tag(arms) {
            return self.searched(b, scrutinee, arms, &|b, arm| {
                scope.enter(|locals, statics| self.body(b, arm.body, locals, statics))
            });
        }
        let join = self.join(*result);
        let tag = b.constant(class, u64::from(self.barb.tag(arm.ctor)));
        let is_this_one = b.compare(Relation::Equal, scrutinee, tag);
        let results = b.if_(
            is_this_one,
            &join,
            |b| {
                let result = scope.enter(|locals, statics| self.body(b, arm.body, locals, statics));
                yielded(b, result, &join);
            },
            |b| {
                let result = self.tags(b, scrutinee, class, rest, scope);
                yielded(b, result, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    /// Whether `arms` are worth a search: every constructor of the type has
    /// an arm of its own, in the order of the tags, and there are enough.
    ///
    /// Tested in turn, eight arms cost 4.4 tests on average and a search
    /// three. Four cost 2.25 against two, which a first test shared with
    /// the code before it outweighs: the `tag-tags` probe ran 11% longer.
    fn has_arm_per_tag(&self, arms: &[TagArm]) -> bool {
        const FEWEST_SEARCHED: usize = 8;
        let owner = self.barb.ctor(arms[0].arm.ctor).owner;
        // With a common payload, sibling arms can share a load and become
        // a single select. Keep the linear tests for small plain enums.
        let fields = self.barb.fields(arms[0].arm.ctor);
        let shared = self.word_bytes >= 4
            && fields.len() == 1
            && matches!(self.carries[owner.index()], Storage::Tagged(_))
            && arms
                .iter()
                .all(|arm| self.barb.fields(arm.arm.ctor) == fields);
        (arms.len() >= FEWEST_SEARCHED || (shared && arms.len() >= 4))
            && arms.len() == self.barb.ctors(owner).len()
            && arms
                .iter()
                .zip(0..)
                .all(|(arm, tag)| self.barb.tag(arm.arm.ctor) == tag)
    }

    /// Finds the arm of `tag` by halving `arms`, which are in the order of
    /// their tags, and lowers it with `lower`.
    fn searched(
        &self,
        b: &mut Builder,
        tag: ValueId,
        arms: &[TagArm],
        lower: &dyn Fn(&mut Builder, &barb::Arm) -> ReturnValue<LoweredValue>,
    ) -> ReturnValue<LoweredValue> {
        if let [only] = arms {
            return lower(b, &only.arm);
        }
        let (below, rest) = arms.split_at(arms.len() / 2);
        // Not a suffix, which joins arms after these: where none of these
        // returns, neither does the search of them.
        let result = arms.iter().fold(ReturnValue::Never, |joint, arm| {
            self.widest(joint, arm.result)
        });
        let first_of_rest = u64::from(self.barb.tag(rest[0].arm.ctor));
        let pivot = b.constant(b.class(tag), first_of_rest);
        let is_below = b.compare(Relation::Less, tag, pivot);
        self.search_halves(b, is_below, result, |b, below_pivot| {
            let arms = if below_pivot { below } else { rest };
            self.searched(b, tag, arms, lower)
        })
    }

    fn search_halves(
        &self,
        b: &mut Builder,
        is_below: ValueId,
        result: ReturnValue<Carried>,
        lower: impl Fn(&mut Builder, bool) -> ReturnValue<LoweredValue>,
    ) -> ReturnValue<LoweredValue> {
        let join = self.join(result);
        let results = b.if_(
            is_below,
            &join,
            |b| {
                let returned = lower(b, true);
                yielded(b, returned, &join);
            },
            |b| {
                let returned = lower(b, false);
                yielded(b, returned, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    pub(super) fn range_search(
        &self,
        b: &mut Builder,
        search: Search,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        let scope = Scope::new(locals, statics);
        let mut carried = scope.carried(b);
        let arms = search
            .segments
            .into_iter()
            .map(|segment| {
                carried.resize(segment.leaf.level, None);
                let result = self.body_result(segment.leaf.body, &mut carried);
                RangeArm { segment, result }
            })
            .collect::<Vec<_>>();
        let lower = |b: &mut Builder, leaf: Leaf| {
            scope.enter(|locals, statics| {
                debug_assert!(locals.len() <= leaf.level, "a leaf is within the search");
                locals.resize(leaf.level, None);
                statics.resize(leaf.level, None);
                self.body(b, leaf.body, locals, statics)
            })
        };
        self.search_ranges(b, search.subject, &arms, search.first_split, &lower)
    }

    fn search_ranges(
        &self,
        b: &mut Builder,
        subject: ValueId,
        arms: &[RangeArm],
        split: Option<usize>,
        lower: &impl Fn(&mut Builder, Leaf) -> ReturnValue<LoweredValue>,
    ) -> ReturnValue<LoweredValue> {
        if let [only] = arms {
            return lower(b, only.segment.leaf);
        }
        let (below, rest) = arms.split_at(split.unwrap_or(arms.len() / 2));
        let start = rest[0].segment.start;
        let pivot = if let Ok(number) = u64::try_from(start) {
            b.constant(width(barb::Bounds::at(number)), number)
        } else {
            b.natural(&num_bigint::BigUint::from(start))
        };
        let is_below = self.arithmetic().compare(b, Relation::Less, subject, pivot);
        let result = arms.iter().fold(ReturnValue::Never, |joint, arm| {
            self.widest(joint, arm.result)
        });
        self.search_halves(b, is_below, result, |b, below_pivot| {
            let arms = if below_pivot { below } else { rest };
            self.search_ranges(b, subject, arms, None, lower)
        })
    }

    /// Matching a cell or a tagged union asks which constructor its tag
    /// says, arm by arm, and each arm takes its fields apart.
    fn cell_tags(
        &self,
        b: &mut Builder,
        lowered: &LoweredValue,
        discriminator: ValueId,
        arms: &[TagArm],
        scope: &Scope<'_>,
    ) -> ReturnValue<LoweredValue> {
        let (
            TagArm {
                arm,
                suffix: result,
                ..
            },
            rest,
        ) = arms.split_first().expect("an arm to match");
        if rest.is_empty() {
            return self.only_arm(b, Some(lowered), arm, scope);
        }
        if self.has_arm_per_tag(arms) {
            return self.searched(b, discriminator, arms, &|b, arm| {
                self.only_arm(b, Some(lowered), arm, scope)
            });
        }
        let join = self.join(*result);
        let class = b.class(discriminator);
        let tag = b.constant(class, u64::from(self.barb.tag(arm.ctor)));
        let is_this_one = b.compare(Relation::Equal, discriminator, tag);
        let results = b.if_(
            is_this_one,
            &join,
            |b| {
                let result = self.only_arm(b, Some(lowered), arm, scope);
                yielded(b, result, &join);
            },
            |b| {
                let result = self.cell_tags(b, lowered, discriminator, rest, scope);
                yielded(b, result, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    /// What a body answers, read off its shape: an `if` has to be told what
    /// its arms leave with before either of them is lowered.
    ///
    /// Local presence is occurrence-specific, not an `ExprId` cache. Reuse the
    /// scratch stack across siblings, restoring it even when a binding exits.
    pub(super) fn body_result(
        &self,
        body: barb::Body,
        carried: &mut Vec<Option<Carried>>,
    ) -> ReturnValue<Carried> {
        let base = carried.len();
        let result = 'body: {
            for &binding in self.barb.bindings(body.bindings) {
                let result = self.expression_result(binding, carried);
                if matches!(result, ReturnValue::Never) {
                    break 'body result;
                }
                carried.push(result.into_option());
            }
            self.expression_result(body.tail, carried)
        };
        carried.truncate(base);
        result
    }

    /// Whether a call of `function` at `expr`, not iterating, does not
    /// come back where it is written: a held loop, its call of the function
    /// holding it, a call never made, a list too long to build, and a loop
    /// no path leaves. Lowering the call writes each as coming back nowhere.
    fn stays(&self, function: barb::FnId, expr: barb::ExprId) -> bool {
        self.enclosing_loop(function).is_some()
            || self.onward.borrow().contains(&expr)
            || match self.callees.get(function.index()) {
                Some(Callee::NeverCalled(_) | Callee::TooLong(_)) => true,
                Some(Callee::Inline { .. }) => !self.leaves(function),
                _ => false,
            }
    }

    fn expression_result(
        &self,
        expr: barb::ExprId,
        carried: &mut Vec<Option<Carried>>,
    ) -> ReturnValue<Carried> {
        match self.barb.expr(expr) {
            barb::Expr::Static(value) => {
                let ty = self.barb.constant(value).owner();
                self.return_kind(ty)
                    .map(|()| self.carried(ty, self.facts.expression_bounds(expr)))
            }
            barb::Expr::Con(ctor, _) => {
                let ty = self.barb.ctor(ctor).owner;
                self.return_kind(ty)
                    .map(|()| self.carried(ty, self.facts.expression_bounds(expr)))
            }
            // A call of itself in tail position iterates again rather
            // than answering here.
            barb::Expr::Call(..) if self.is_loop_back_edge(expr) => ReturnValue::Never,
            // So does a held loop, and its call of the function holding it;
            // and a call never made does not come back where it is written.
            barb::Expr::Call(function, _) if self.stays(function, expr) => ReturnValue::Never,
            barb::Expr::Call(function, _) => {
                let ty = self.barb.function(function).result;
                self.return_kind(ty)
                    .map(|()| self.carried(ty, self.facts.expression_bounds(expr)))
            }
            barb::Expr::Match(_, arms) => {
                let base = carried.len();
                let mut result = ReturnValue::Never;
                for arm in reachable(self.barb, arms, self.facts.scrutinee_bounds(expr)) {
                    carried.extend(self.fields_carried(arm.ctor));
                    result = self.widest(result, self.body_result(arm.body, carried));
                    carried.truncate(base);
                }
                result
            }
            barb::Expr::Atom(atom) => match carried[atom.0.index()] {
                Some(Carried::One(class @ Class::Cell(_))) => {
                    ReturnValue::Value(Carried::One(class))
                }
                Some(Carried::One(_)) => ReturnValue::Value(Carried::One(self.width(expr))),
                Some(flat @ Carried::Flat(_)) => ReturnValue::Value(flat),
                None => ReturnValue::Nothing,
            },
        }
    }

    /// Whether a type answers with a value, nothing where it carries
    /// nothing, and nothing ever where it has no values at all.
    pub(super) fn return_kind(&self, id: barb::TypeId) -> ReturnValue<()> {
        if uninhabited(self.barb, id) {
            return ReturnValue::Never;
        }
        self.carries[id.index()].carried().then_some(()).into()
    }
}

/// One less than `value`, which is not zero: below its least too.
fn predecessor(b: &mut Builder, value: ValueId) -> ValueId {
    let class = match b.class(value) {
        Class::Bounded(bounds) => Class::Bounded(barb::Bounds {
            low: bounds.low.saturating_sub(1),
            ..bounds
        }),
        class => class,
    };
    let one = b.constant(class.down_to_zero(), 1);
    b.binary_at(class, Binary::Sub, value, one)
}
