//! Releases objects that hold objects of their own type without a stack.
//!
//! A tree or a tape of any depth can be released, because an object that has to
//! wait is linked to the others that do, through the word of its count. Nothing
//! else needs the count of a dead object. Two kinds of object wait:
//!
//! - a buffer, while an element of it is released. Its header says from which
//!   element to go on.
//! - a cell or a buffer that a dead object held beside another one. The other
//!   one is released first.
//!
//! Each class of a nest has a routine `free(object, waiting)`. It releases an
//! object whose last claim is gone, and ends in a tail call to the next one, so
//! the first call returns when none waits.

use super::super::natural::Counted;
use super::super::{Binary, Builder, FunctionId, Offset, Program, Relation, ValueId, Width};
use super::{A, Claims, Header, W, address_bits, number};

/// Ends the list of the objects that wait. No object has this address. Zero
/// would be the count of a free block, which some heaps join with the block
/// before it.
const END: u64 = 1;

/// Where the address of an object that waits says which class it is of.
#[derive(Clone, Copy)]
enum Marks {
    /// Only one class waits.
    None,
    /// In as many of the lowest bits, which are zero in every address.
    Low(u16),
    /// In the highest byte, which no address on a 64-bit target uses.
    High,
}

impl Marks {
    /// Returns `None` if an address has no room to tell the classes apart. The
    /// lowest bits of a cell's address can already hold its tag.
    fn choose(header: Header, classes: &[Candidate]) -> Option<Self> {
        let waiting = || classes.iter().filter(|class| class.waits);
        let count = waiting().count();
        let low = address_bits(header.word_bits());
        let free = !header.is_in_address() || waiting().all(|class| class.buffer);
        match count {
            0 => None,
            1 => Some(Self::None),
            _ if free && count <= 1 << low => Some(Self::Low(low)),
            _ if header.word_bits() == 64 && count <= 256 => Some(Self::High),
            _ => None,
        }
    }

    /// Returns the word to add to the address of an object of the `n`th class.
    const fn word(self, n: u64) -> u64 {
        match self {
            Self::None => 0,
            Self::Low(_) => n,
            Self::High => n << 56,
        }
    }

    /// Returns which bits hold the mark.
    const fn mask(self) -> u64 {
        match self {
            Self::None => 0,
            Self::Low(bits) => (1 << bits) - 1,
            Self::High => 255 << 56,
        }
    }
}

/// A class of objects that can hold each other.
#[derive(Clone, Copy)]
pub(in crate::ir) struct Member {
    /// `free(object, waiting)`.
    pub free: FunctionId,
    pub waits: Option<Waits>,
}

/// How an object that waits is recognized.
#[derive(Clone, Copy)]
pub(in crate::ir) struct Waits {
    /// What its address is marked with if several classes wait.
    mark: u64,
    /// Whether it is a buffer, whose address holds no code.
    buffer: bool,
}

/// Classes that can all hold each other, directly or through others.
#[derive(Clone)]
pub(in crate::ir) struct Nest {
    /// Each class by the routine that releases a claim to one of its objects.
    members: Vec<(FunctionId, Member)>,
    /// `free.next(waiting)`, if several classes wait.
    next: Option<FunctionId>,
    marks: Marks,
    header: Header,
}

/// A class before its routines are declared.
pub(super) struct Candidate {
    pub release: FunctionId,
    pub buffer: bool,
    pub waits: bool,
}

impl Nest {
    /// Returns `None` if a chain of these classes needs no stack without a
    /// nest, or if an address has no room to tell apart those that wait.
    pub(super) fn declare(
        program: &mut Program,
        header: Header,
        classes: &[Candidate],
    ) -> Option<Self> {
        let marks = Marks::choose(header, classes)?;
        let mut waiting = 0..;
        let members = classes
            .iter()
            .map(|class| {
                let waits = class.waits.then(|| Waits {
                    mark: marks.word(waiting.next().expect("numbers go on")),
                    buffer: class.buffer,
                });
                let name = if class.buffer {
                    "seq.free"
                } else {
                    "cell.free"
                };
                let free = program.declare(name, &[A, W], &[]);
                (class.release, Member { free, waits })
            })
            .collect();
        let next = (!matches!(marks, Marks::None)).then(|| program.declare("free.next", &[W], &[]));
        let nest = Self {
            members,
            next,
            marks,
            header,
        };
        if let Some(next) = next {
            program.define(next, |b, args| nest.go_on_with(b, args[0]));
        }
        Some(nest)
    }

    /// Returns the class whose claims `release` gives up, if it is in the nest.
    pub(in crate::ir) fn member(&self, release: FunctionId) -> Option<Member> {
        let found = self.members.iter().find(|(of, _)| *of == release);
        found.map(|&(_, member)| member)
    }

    /// Writes the body of `release(object)`: it frees an object with one claim,
    /// and counts down any other.
    pub(in crate::ir) fn define_release(
        &self,
        program: &mut Program,
        claims: Claims,
        release: FunctionId,
        code: Option<u64>,
    ) {
        let member = self.member(release).expect("a class of the nest");
        program.define(release, |b, args| {
            let object = if self.is_buffer(member) {
                args[0]
            } else {
                self.header.block(b, args[0], code).at
            };
            let refs = b.load(Width::Word, object, Offset::Words(1));
            let one = number(b, 1);
            let last = b.compare(Relation::Equal, refs, one);
            b.exit_if(last, |b| {
                let end = number(b, END);
                b.tail_call(member.free, &[args[0], end]);
            });
            b.call(claims.naturals, &[object]);
            b.ret(&[]);
        });
    }

    fn is_buffer(&self, member: Member) -> bool {
        member.waits.is_some_and(|waits| waits.buffer)
    }

    /// Releases a claim to `object`, whose class is `member`. If it is the last
    /// claim, the object waits. Returns the objects that wait then.
    pub(in crate::ir) fn put(
        b: &mut Builder<'_>,
        claims: Claims,
        object: Counted,
        (member, waiting): (Member, ValueId),
    ) -> ValueId {
        let waits = member.waits.expect("a class whose objects can wait");
        let counting = claims.counting.expect("a nest counts in place");
        counting.give_or(b, object, waiting, |b| {
            b.store(Width::Word, object.at, object.count, waiting);
            waits.marked(b, object.passed)
        })
    }

    /// Releases the claims in `held`, the last one with a tail call, and then
    /// frees what waits.
    pub(super) fn give_all(
        &self,
        b: &mut Builder<'_>,
        claims: Claims,
        held: &[(Counted, Member)],
        waiting: ValueId,
    ) {
        let Some((&(last, member), others)) = held.split_last() else {
            return self.go_on(b, waiting);
        };
        let waiting = others.iter().fold(waiting, |waiting, &(object, member)| {
            Self::put(b, claims, object, (member, waiting))
        });
        let counting = claims.counting.expect("a nest counts in place");
        counting.give_or_exit(b, last, |b| {
            b.tail_call(member.free, &[last.passed, waiting]);
        });
        self.go_on(b, waiting);
    }

    /// Lets `buffer` wait. Its header must say which elements it still holds.
    pub(in crate::ir) fn pause(
        b: &mut Builder<'_>,
        member: Member,
        buffer: ValueId,
        waiting: ValueId,
    ) -> ValueId {
        let waits = member.waits.expect("a class whose objects can wait");
        b.store(Width::Word, buffer, Offset::Words(1), waiting);
        waits.marked(b, buffer)
    }

    /// Frees the next object that waits, or returns if there is none.
    pub(in crate::ir) fn go_on(&self, b: &mut Builder<'_>, waiting: ValueId) {
        let end = number(b, END);
        let done = b.compare(Relation::Equal, waiting, end);
        b.exit_if(done, |b| b.ret(&[]));
        match self.next {
            Some(next) => b.tail_call(next, &[waiting]),
            None => self.go_on_with(b, waiting),
        }
    }

    fn go_on_with(&self, b: &mut Builder<'_>, waiting: ValueId) {
        let mut members = self
            .members
            .iter()
            .filter_map(|(_, member)| member.waits.map(|waits| (member.free, waits)));
        let (free, waits) = members.next().expect("a nest has a class that waits");
        if self.next.is_none() {
            return self.resume(b, free, waits.buffer, waiting);
        }
        let marks = number(b, self.marks.mask());
        let mark = b.binary(Binary::And, waiting, marks);
        let object = b.binary(Binary::Sub, waiting, mark);
        for (other, waits) in members {
            let expected = number(b, waits.mark);
            let is = b.compare(Relation::Equal, mark, expected);
            b.exit_if(is, |b| self.resume(b, other, waits.buffer, object));
        }
        self.resume(b, free, waits.buffer, object);
    }

    /// Takes `object` from the objects that wait and frees it. Its count is one
    /// again, as the routine that frees its block expects.
    fn resume(&self, b: &mut Builder<'_>, free: FunctionId, buffer: bool, object: ValueId) {
        let object = b.convert(A, object);
        let at = if buffer {
            object
        } else {
            self.header.block(b, object, None).at
        };
        let waiting = b.load(Width::Word, at, Offset::Words(1));
        let one = number(b, 1);
        b.store(Width::Word, at, Offset::Words(1), one);
        b.tail_call(free, &[object, waiting]);
    }
}

impl Waits {
    fn marked(self, b: &mut Builder<'_>, object: ValueId) -> ValueId {
        let object = b.convert(W, object);
        if self.mark == 0 {
            return object;
        }
        let mark = number(b, self.mark);
        b.binary(Binary::Or, object, mark)
    }
}
