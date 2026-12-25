//! Keeps the pages of released large blocks for later ones.
//!
//! Without this, a loop that builds large values in each round and drops those
//! of the round before would map all their pages, take a page fault on each,
//! and unmap them again, in every round.
//!
//! So a few runs of pages are kept. A new block takes a run of exactly its size
//! if there is one. Otherwise it takes the front of the longest run, because a
//! list that is still being built can then grow into the rest. A block that
//! grows takes the front of a run directly after it, and a released block joins
//! a run next to it.
//!
//! The kept pages and the blocks in use together never exceed the most that
//! blocks have used at once.

use super::{
    A, Binary, Builder, DataId, FunctionId, Offset, Program, Relation, ValueId, W, Width, add,
    address, declare, lt, number, sub,
};

/// The most runs of pages that are kept.
pub(super) const SLOTS: u64 = 4;

#[derive(Clone, Copy, Debug)]
pub(super) struct Kept {
    /// Two words for each slot: the address of a run and its size in bytes. The
    /// size is zero if the slot is empty.
    slots: DataId,
    /// One word: how many bytes may be kept. This is the most that blocks have
    /// used at once, less what they use now.
    room: DataId,
    word: u64,
    /// The greatest number a word holds.
    max: u64,
    /// `nat.keep_pages(at, bytes)` keeps the pages of a released block.
    keep: FunctionId,
    /// `nat.take_pages(bytes)` takes this many bytes of kept pages into use and
    /// returns their address, or zero if no run is long enough.
    take: FunctionId,
    /// `nat.fresh_pages(bytes)` counts bytes that are about to be mapped as in
    /// use, and unmaps kept pages that are now over the limit.
    fresh: FunctionId,
    /// `nat.unmap_pages()` unmaps every run.
    unmap_all: FunctionId,
}

/// A slot's address and its contents.
struct Run {
    slot: ValueId,
    base: ValueId,
    bytes: ValueId,
}

impl Kept {
    pub(super) fn append(p: &mut Program, word: u64, max: u64, unmap: FunctionId) -> Self {
        let bytes = usize::try_from(word).expect("a word's bytes");
        let padding = (bytes - p.globals().len() % bytes) % bytes;
        if padding != 0 {
            p.global(&vec![0; padding]);
        }
        let slots = usize::try_from(SLOTS).expect("a few slots");
        let kept = Self {
            slots: p.global(&vec![0; 2 * slots * bytes]),
            room: p.global(&vec![0; bytes]),
            word,
            max,
            keep: declare(p, "nat.keep_pages", &[W, W], &[]),
            take: declare(p, "nat.take_pages", &[W], &[W]),
            fresh: declare(p, "nat.fresh_pages", &[W], &[]),
            unmap_all: declare(p, "nat.unmap_pages", &[], &[]),
        };
        p.define(kept.keep, |b, args| kept.define_keep(b, args, unmap));
        p.define(kept.take, |b, args| kept.define_take(b, args[0]));
        p.define(kept.fresh, |b, args| kept.define_fresh(b, args[0], unmap));
        p.define(kept.unmap_all, |b, _| {
            kept.each(b, &[], |b, run, _| {
                b.when(run.bytes, |b| {
                    let at = b.convert(A, run.base);
                    b.call(unmap, &[at, run.bytes]);
                    let none = number(b, 0);
                    b.store(Width::Word, run.slot, Offset::Words(1), none);
                });
                Vec::new()
            });
            b.ret(&[]);
        });
        kept
    }

    pub(super) const fn slots(self) -> DataId {
        self.slots
    }

    pub(super) fn keep(self, b: &mut Builder<'_>, base: ValueId, bytes: ValueId) {
        b.call(self.keep, &[base, bytes]);
    }

    pub(super) fn take(self, b: &mut Builder<'_>, bytes: ValueId) -> ValueId {
        b.call_one(self.take, &[bytes])
    }

    pub(super) fn fresh(self, b: &mut Builder<'_>, bytes: ValueId) {
        b.call(self.fresh, &[bytes]);
    }

    pub(super) fn unmap_all(self, b: &mut Builder<'_>) {
        b.call(self.unmap_all, &[]);
    }

    /// Runs `step` on each slot. The first step gets `first`, each later one
    /// gets the values that the step before it returned, and the last step's
    /// values are the result.
    fn each(
        self,
        b: &mut Builder<'_>,
        first: &[ValueId],
        step: impl FnOnce(&mut Builder<'_>, &Run, &[ValueId]) -> Vec<ValueId>,
    ) -> Vec<ValueId> {
        let start = number(b, 0);
        let state: Vec<_> = std::iter::once(start)
            .chain(first.iter().copied())
            .collect();
        b.loop_(&state, &vec![W; first.len()], |b, state| {
            let slots = b.address_of(self.slots);
            let slot = address(b, slots, state[0]);
            let run = Run {
                slot,
                base: b.load(Width::Word, slot, Offset::Words(0)),
                bytes: b.load(Width::Word, slot, Offset::Words(1)),
            };
            let mut next = step(b, &run, &state[1..]);
            let stride = number(b, 2 * self.word);
            let after = add(b, state[0], stride);
            let end = number(b, 2 * self.word * SLOTS);
            let more = lt(b, after, end);
            b.exit_unless(more, |b| b.break_(&next));
            next.insert(0, after);
            b.continue_(&next);
        })
    }

    /// Counts `bytes` as no longer in use.
    pub(super) fn give_up(self, b: &mut Builder<'_>, bytes: ValueId) {
        self.change_room(b, Binary::Add, bytes);
    }

    /// Counts `bytes` of kept pages as in use.
    fn put_to_use(self, b: &mut Builder<'_>, bytes: ValueId) {
        self.change_room(b, Binary::Sub, bytes);
    }

    fn change_room(self, b: &mut Builder<'_>, by: Binary, bytes: ValueId) -> ValueId {
        let at = b.address_of(self.room);
        let room = b.load(Width::Word, at, Offset::Words(0));
        let room = b.binary(by, room, bytes);
        b.store(Width::Word, at, Offset::Words(0), room);
        room
    }

    fn define_fresh(self, b: &mut Builder<'_>, bytes: ValueId, unmap: FunctionId) {
        // The subtraction stops at zero: if more is in use than ever before,
        // nothing may be kept.
        let room = self.change_room(b, Binary::Monus, bytes);
        self.each(b, &[room], |b, run, left| {
            let over = lt(b, left[0], run.bytes);
            b.if_(
                over,
                &[W],
                |b| {
                    let at = add(b, run.base, left[0]);
                    let at = b.convert(A, at);
                    let rest = sub(b, run.bytes, left[0]);
                    b.call(unmap, &[at, rest]);
                    b.store(Width::Word, run.slot, Offset::Words(1), left[0]);
                    let none = number(b, 0);
                    b.yield_(&[none]);
                },
                |b| {
                    let left = sub(b, left[0], run.bytes);
                    b.yield_(&[left]);
                },
            )
        });
        b.ret(&[]);
    }

    fn define_keep(self, b: &mut Builder<'_>, args: &[ValueId], unmap: FunctionId) {
        let (base, bytes) = (args[0], args[1]);
        self.give_up(b, bytes);
        let end = add(b, base, bytes);
        let most = number(b, self.max);
        let none = number(b, 0);
        let least = self.each(b, &[none, most], |b, run, least| {
            let follows = b.compare(Relation::Equal, end, run.base);
            let joined = add(b, bytes, run.bytes);
            b.exit_if(follows, |b| {
                put(b, run.slot, base, joined);
                b.ret(&[]);
            });
            let run_end = add(b, run.base, run.bytes);
            let precedes = b.compare(Relation::Equal, run_end, base);
            b.exit_if(precedes, |b| {
                put(b, run.slot, run.base, joined);
                b.ret(&[]);
            });
            let less = lt(b, run.bytes, least[1]);
            let named = b.convert(W, run.slot);
            either(b, less, &[named, run.bytes], least)
        });
        let slot = b.convert(A, least[0]);
        // Every slot may already hold a run. The shortest one is then unmapped.
        b.when(least[1], |b| {
            let at = b.load(Width::Word, slot, Offset::Words(0));
            let at = b.convert(A, at);
            b.call(unmap, &[at, least[1]]);
        });
        put(b, slot, base, bytes);
        b.ret(&[]);
    }

    fn define_take(self, b: &mut Builder<'_>, bytes: ValueId) {
        let none = number(b, 0);
        let best = self.each(b, &[none, none], |b, run, best| {
            let exact = b.compare(Relation::Equal, run.bytes, bytes);
            b.exit_if(exact, |b| {
                self.put_to_use(b, bytes);
                b.store(Width::Word, run.slot, Offset::Words(1), none);
                b.ret(&[run.base]);
            });
            let more = lt(b, best[1], run.bytes);
            let named = b.convert(W, run.slot);
            either(b, more, &[named, run.bytes], best)
        });
        let enough = lt(b, bytes, best[1]);
        b.exit_unless(enough, |b| b.ret(&[none]));
        self.put_to_use(b, bytes);
        let slot = b.convert(A, best[0]);
        let base = b.load(Width::Word, slot, Offset::Words(0));
        let after = add(b, base, bytes);
        let left = sub(b, best[1], bytes);
        put(b, slot, after, left);
        b.ret(&[base]);
    }

    /// Takes `more` bytes at `end` if a run starts there and is long enough.
    /// Returns whether it did.
    pub(super) fn take_at(self, b: &mut Builder<'_>, end: ValueId, more: ValueId) -> ValueId {
        let no = number(b, 0);
        self.each(b, &[no], |b, run, taken| {
            let follows = b.compare(Relation::Equal, end, run.base);
            let enough = b.both(follows, |b| {
                let short = lt(b, run.bytes, more);
                let zero = number(b, 0);
                b.compare(Relation::Equal, short, zero)
            });
            b.when(enough, |b| {
                let after = add(b, end, more);
                let left = sub(b, run.bytes, more);
                put(b, run.slot, after, left);
                self.put_to_use(b, more);
            });
            let one = number(b, 1);
            either(b, enough, &[one], taken)
        })[0]
    }
}

/// Returns `then` if `condition` is true, and `otherwise` if not.
fn either(
    b: &mut Builder<'_>,
    condition: ValueId,
    then: &[ValueId],
    otherwise: &[ValueId],
) -> Vec<ValueId> {
    b.if_(
        condition,
        &vec![W; then.len()],
        |b| b.yield_(then),
        |b| b.yield_(otherwise),
    )
}

fn put(b: &mut Builder<'_>, slot: ValueId, base: ValueId, bytes: ValueId) {
    b.store(Width::Word, slot, Offset::Words(0), base);
    b.store(Width::Word, slot, Offset::Words(1), bytes);
}
