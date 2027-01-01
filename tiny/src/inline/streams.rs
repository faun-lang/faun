//! A tail call that appends one item can pass the next state of the fold
//! instead. The loop also counts the items if its caller reads the length.
use super::{Args, Bin, BlockId, Body, End, Functions, Host, Inst, LARGE, Repr, Val, Writer, wide};
use crate::check::{FLAGS, INTS, MOST_WORDS};
use crate::ssa::{FunId, REGISTER_RESULTS, narrow};
use std::ops::Range;

mod readers;
use readers::Reader;

impl Repr {
    pub(super) fn streamable(self) -> bool {
        self.kind().is_some() || matches!(self.ty(), INTS..=FLAGS)
    }
}

/// The caller may give a recursive reader its initial state directly.
pub(super) fn builder(code: &[(Val, Inst)], list: Val) -> Option<(Range<usize>, FunId, Args)> {
    let end = code.len() - usize::from(matches!(code.last()?.1, Inst::Length(_)));
    let start = code[..end]
        .iter()
        .rposition(|c| !matches!(c.1, Inst::Num(_) | Inst::Record(_)))?;
    let (v, Inst::Call(id, args)) = code[start] else {
        return None;
    };
    (v == list).then_some((start..end, id, args))
}

impl Functions {
    pub(super) fn stream(&mut self, body: usize, at: usize, list: Val) -> Option<()> {
        let f = self.all.get(body);
        let (setup, build, args) = builder(&f.code[..at], list)?;
        let arg = *f.args(args).last()?;
        let make = self.table[build.index()];
        if !make.recursive || make.framed || !matches!(f.op(arg)?, Inst::Literal(a,b) if a==b) {
            return None;
        }
        let make = self.all.get(wide(make.body));
        if make.code.len() > LARGE {
            return None;
        }
        let producer = make.producer(build)?;
        let (results, count) = f.fold_calls(setup.end, list)?;
        let readers = self.stream_readers(make, f, &f.code[setup.end..results.end])?;
        let mut worker = Writer::default();
        worker.stream(&producer, &readers, count)?;
        // Charge the loop we keep. Walkers can still contain their old bodies,
        // and several readers can share the same calculation.
        if worker.ssa.code.len() > LARGE {
            return None;
        }
        let id = FunId::new(self.table.len());
        self.add(id.index(), &worker.ssa);
        let args = Args::new(args.range().start..args.range().end - 1);
        self.stream_call(body, setup.start, Inst::Call(id, args), count, results);
        Some(())
    }

    fn stream_readers<'a>(
        &'a self,
        make: Body<'_>,
        f: Body<'a>,
        calls: &[(Val, Inst)],
    ) -> Option<Vec<Reader<'a>>> {
        let mut readers = Vec::with_capacity(calls.len());
        let list = make.result()?;
        for &(_, inst) in calls {
            let Inst::Call(fold, args) = inst else {
                continue;
            };
            let read = self.table[fold.index()];
            if read.framed || read.recursive {
                return None;
            }
            let read = self.all.get(wide(read.body));
            if read.code.len() > LARGE || list != read.repr[0].owned() {
                return None;
            }
            readers.push(self.reader(read, f, &f.operands[args.range()])?);
        }
        Some(readers)
    }

    fn stream_call(
        &mut self,
        body: usize,
        build: usize,
        call: Inst,
        count: Option<usize>,
        results: Range<usize>,
    ) {
        let [values, _, code, ..] = self.all.start(body);
        let all = &mut self.all.all;
        let ops = &mut all.code[code..self.all.ends[body][2]];
        let list = ops[build].0;
        if results.start != build {
            all.repr[values + list.index()] = Repr::NUMERAL;
            ops[build].1 = Inst::Num(0);
        }
        if let Some(pos) = count {
            let size = ops[results.start + pos].0;
            all.repr[values + size.index()] = Repr::WORD;
            for (_, inst) in &mut ops[results.end..] {
                if matches!(inst, Inst::Length(v) if *v==list) {
                    *inst = Inst::Binary(Bin::To, size, size);
                }
            }
        }
        let start = results.start;
        ops[start].1 = call;
        for i in 1..results.len() {
            ops[start + i].1 = Inst::Result(narrow(i));
        }
    }
}

struct Producer<'a> {
    f: Body<'a>,
    test: Val,
    more: bool,
    next: &'a [Val],
    skip: Option<Skip<'a>>,
    fields: [Val; MOST_WORDS],
}

impl Producer<'_> {
    fn bind(&self, first: Val, index: Option<Val>) -> Vec<Val> {
        let mut make = vec![Val::NONE; self.f.repr.len()];
        for (i, x) in make[..self.next.len()].iter_mut().enumerate() {
            *x = first + i;
        }
        if let Some(i) = index {
            for v in self.lengths() {
                make[v.index()] = i;
            }
        }
        make
    }

    fn lengths(&self) -> impl Iterator<Item = Val> {
        let list = Val::new(self.next.len());
        self.f
            .code
            .iter()
            .filter_map(move |&(v, op)| matches!(op, Inst::Length(x) if x == list).then_some(v))
    }
}

struct Tail<'a> {
    call: Val,
    next: &'a [Val],
    list: Val,
}

struct Skip<'a> {
    test: Val,
    when: bool,
    tail: Tail<'a>,
}

impl<'a> Body<'a> {
    /// Count calls and reserve one result for all the length reads.
    /// Also check whether a call can take the slot of its last argument.
    fn fold_uses(self, list: Val, previous: Val) -> Option<(usize, bool, bool)> {
        let (mut uses, mut previous_uses) = (0, 0);
        self.each_read(|x| {
            uses += usize::from(x == list);
            previous_uses += usize::from(x == previous);
        });
        let lengths = self
            .code
            .iter()
            .filter(|c| matches!(c.1, Inst::Length(x) if x == list))
            .count();
        let left = uses.checked_sub(lengths)?;
        if left == 0 || left + usize::from(lengths != 0) > REGISTER_RESULTS {
            return None;
        }
        Some((left, lengths != 0, previous_uses == 1))
    }

    /// Keep each fold's value number as a result. A length between folds
    /// takes a result too. A length read later can reuse the list's number.
    fn fold_calls(self, at: usize, list: Val) -> Option<(Range<usize>, Option<usize>)> {
        let previous = self.code[at - 1].0;
        if previous == Val::NONE {
            return None;
        }
        let (mut left, length, single) = self.fold_uses(list, previous)?;
        let block = self.blocks.partition_point(|b| b.range().end <= at);
        let mut count = None;
        for (i, &(v, inst)) in self.code[at..self.blocks[block].range().end]
            .iter()
            .enumerate()
        {
            if v != previous + (i + 1) {
                return None;
            }
            match inst {
                Inst::Call(_, a) if self.args(a).first() == Some(&list) => left -= 1,
                Inst::Length(x)
                    if x == list && count.is_none() && self.repr[v.index()] == Repr::WORD =>
                {
                    count = Some(i);
                }
                _ => return None,
            }
            if left == 0 {
                let end = at + i + 1;
                return Some(if length && count.is_none() {
                    // A later length needs one more result. The slot before
                    // the first call must hold the list or a private argument.
                    let private = single
                        && matches!(self.code[at].1, Inst::Call(_, a) if self.args(a).contains(&previous));
                    if previous != list && !private {
                        return None;
                    }
                    (at - 1..end, Some(0))
                } else {
                    (at..end, count)
                });
            }
        }
        None
    }

    fn op(self, v: Val) -> Option<Inst> {
        self.run().find(|c| c.0 == v).map(|c| c.1)
    }

    fn offset(self, at: Val, index: Val, list: Val) -> bool {
        let repr = self.repr[list.index()];
        let width = repr.stride() / repr.unit();
        let at = match self.op(at) {
            Some(Inst::Binary(Bin::Add, x, z)) if matches!(self.op(z), Some(Inst::Num(0))) => x,
            _ => at,
        };
        if width == 1 {
            return at == index;
        }
        matches!(self.op(at),Some(Inst::Binary(Bin::Mul,x,n)) if x==index && matches!(self.op(n),Some(Inst::Words(w,1)) if w==width))
    }

    fn producer(self, build: FunId) -> Option<Producer<'a>> {
        if !matches!(self.blocks.len(), 4 | 7) {
            return None;
        }
        let head = &self.blocks[0];
        let End::Branch(test, yes, no) = head.end else {
            return None;
        };
        let list = head.params().next_back()?;
        let done = BlockId::new(self.blocks.len() - 1);
        let end = &self.blocks[done.index()];
        if end.params().ne([self.final_value()?]) || !end.code.is_empty() {
            return None;
        }
        let step = if self.passes(yes, done) == Some(list) {
            no
        } else if self.passes(no, done) == Some(list) {
            yes
        } else {
            return None;
        };
        let (tail, skip) = if done.index() == 3 {
            (self.tail(self.passes(step, done)?, build)?, None)
        } else {
            let (tail, skip) = self.conditional_tail(step, done, build, list)?;
            (tail, Some(skip))
        };
        let calls = [tail.call, skip.as_ref().map_or(tail.call, |s| s.tail.call)];
        let fields = self.appended_fields(list, tail.list, calls)?;
        Some(Producer {
            f: self,
            test,
            more: step == yes,
            next: tail.next,
            skip,
            fields,
        })
    }

    fn passes(self, from: BlockId, to: BlockId) -> Option<Val> {
        match self.blocks[from.index()].end {
            End::Jump(dest, args) if dest == to && args.len() == 1 => Some(self.args(args)[0]),
            _ => None,
        }
    }

    fn tail(self, call: Val, build: FunId) -> Option<Tail<'a>> {
        let Inst::Call(id, args) = self.op(call)? else {
            return None;
        };
        let (&list, next) = self.operands[args.range()].split_last()?;
        (id == build).then_some(Tail { call, next, list })
    }

    /// A branch can choose the recursive call, or just the list it takes.
    fn conditional_tail(
        self,
        step: BlockId,
        done: BlockId,
        build: FunId,
        list: Val,
    ) -> Option<(Tail<'a>, Skip<'a>)> {
        let End::Branch(test, left, right) = self.blocks[step.index()].end else {
            return None;
        };
        let End::Jump(join, _) = self.blocks[left.index()].end else {
            return None;
        };
        let yes = self.passes(left, join)?;
        let no = self.passes(right, join)?;
        let result = self.passes(join, done)?;
        let param = self.blocks[join.index()].params().next()?;
        let (yes, no) = if result == param {
            (self.tail(yes, build)?, self.tail(no, build)?)
        } else {
            let tail = self.tail(result, build)?;
            if tail.list != param {
                return None;
            }
            (Tail { list: yes, ..tail }, Tail { list: no, ..tail })
        };
        let when = yes.list == list;
        let (tail, skipped) = if when { (no, yes) } else { (yes, no) };
        (skipped.list == list).then_some((
            tail,
            Skip {
                test,
                when,
                tail: skipped,
            },
        ))
    }

    fn appended_fields(
        self,
        list: Val,
        appended: Val,
        calls: [Val; 2],
    ) -> Option<[Val; MOST_WORDS]> {
        let Inst::Host(Host::Append, append) = self.op(appended)? else {
            return None;
        };
        let &[xs, end] = self.args(append) else {
            return None;
        };
        if xs != list || !matches!(self.op(end),Some(Inst::Length(x)) if x==list) {
            return None;
        }
        let mut fields = [Val::NONE; MOST_WORDS];
        for &(v, inst) in self.code {
            if v == Val::NONE {
                return None;
            }
            match inst {
                Inst::Num(_) | Inst::Binary(..) | Inst::Length(_) | Inst::Words(..) => (),
                Inst::Store(x, i, value, n) if x == appended && self.offset(i, end, list) => {
                    *fields.get_mut(usize::from(n))? = value;
                }
                _ if v == appended || calls.contains(&v) => (),
                _ => return None,
            }
        }
        Some(fields)
    }
}

impl Writer {
    fn scalar(&mut self, f: Body<'_>, v: Val, names: &mut [Val]) -> Option<Val> {
        if names[v.index()] != Val::NONE {
            return Some(names[v.index()]);
        }
        let inst = match f.op(v)? {
            inst @ Inst::Num(_) => inst,
            Inst::Binary(op, a, b) => {
                Inst::Binary(op, self.scalar(f, a, names)?, self.scalar(f, b, names)?)
            }
            _ => return None,
        };
        names[v.index()] = self.push(inst, f.repr[v.index()]);
        Some(names[v.index()])
    }

    fn stream(
        &mut self,
        p: &Producer<'_>,
        readers: &[Reader<'_>],
        count: Option<usize>,
    ) -> Option<()> {
        let arity = p.next.len();
        let inputs = p.f.repr[..arity].iter().copied();
        self.start(inputs.clone());
        let mut initial = Vec::new();
        for r in readers {
            let mut names = vec![Val::NONE; r.seed.repr.len()];
            for &v in r.initial {
                initial.push(self.scalar(r.seed, v, &mut names)?);
            }
        }
        // One length gives the append position. Any other reads need the count.
        let size = (count.is_some() || p.lengths().nth(1).is_some())
            .then(|| self.push(Inst::Num(0), Repr::WORD));
        let width = initial.len();
        let params = self
            .ssa
            .arguments((0..arity).map(Val::new).chain(initial).chain(size));
        let header = BlockId::new(1);
        self.end(End::Jump(header, params), true);
        let states = readers.iter().flat_map(Reader::states);
        let types = inputs.chain(states).chain(size.map(|_| Repr::WORD));
        let first = self.start(types.clone());
        let acc = first + arity;
        let index = size.map(|_| acc + width);
        let mut make = p.bind(first, index);
        self.stream_test(p, &mut make)?;
        let next = self.stream_step(p, readers, &mut make, acc, index)?;
        let args = self.ssa.arguments(next);
        self.stream_back(p, header, args, types);
        self.stream_results(readers, acc, count.zip(index))
    }

    fn stream_results(
        &mut self,
        readers: &[Reader<'_>],
        mut state: Val,
        count: Option<(usize, Val)>,
    ) -> Option<()> {
        self.start(std::iter::empty());
        let index = count.map(|x| x.1);
        let mut answers = Vec::new();
        for r in readers {
            answers.push(self.scalar(r.f, r.result, &mut r.bind(&mut state, index))?);
        }
        if let Some((pos, index)) = count {
            answers.insert(pos, index);
        }
        let out = self.ssa.arguments(answers);
        self.end(End::Return(out), false);
        self.close();
        Some(())
    }

    fn stream_step(
        &mut self,
        p: &Producer<'_>,
        readers: &[Reader<'_>],
        make: &mut [Val],
        mut state: Val,
        index: Option<Val>,
    ) -> Option<Vec<Val>> {
        let mut next = Vec::new();
        for &v in p.next {
            next.push(self.scalar(p.f, v, make)?);
        }
        for r in readers {
            let mut read = r.bind(&mut state, index);
            self.read_fields(p, r, make, &mut read)?;
            for &v in r.next {
                next.push(self.scalar(r.f, v, &mut read)?);
            }
        }
        if let Some(i) = index {
            let one = self.push(Inst::Num(1), Repr::WORD);
            next.push(self.push(Inst::Binary(Bin::Add, i, one), Repr::WORD));
        }
        Some(next)
    }

    fn stream_test(&mut self, p: &Producer<'_>, make: &mut [Val]) -> Option<()> {
        self.search_body(self.block());
        let test = self.scalar(p.f, p.test, make)?;
        let step = BlockId::new(3);
        let done = BlockId::new(if p.skip.is_some() { 7 } else { 4 });
        self.end(
            if p.more {
                End::Branch(test, step, done)
            } else {
                End::Branch(test, done, step)
            },
            true,
        );
        self.start(std::iter::empty());
        if let Some(skip) = &p.skip {
            let test = self.scalar(p.f, skip.test, make)?;
            let (pass, append) = (BlockId::new(4), BlockId::new(5));
            self.end(
                if skip.when {
                    End::Branch(test, pass, append)
                } else {
                    End::Branch(test, append, pass)
                },
                true,
            );
            self.start(std::iter::empty());
            let mut names = make.to_vec();
            let mut next = vec![];
            for &x in skip.tail.next {
                next.push(self.scalar(p.f, x, &mut names)?);
            }
            // Skipping an item passes every accumulator and the count unchanged.
            next.extend(self.ssa.blocks[1].params().skip(p.next.len()));
            let args = self.ssa.arguments(next);
            self.end(End::Jump(BlockId::new(6), args), true);
            self.start(std::iter::empty());
        }
        Some(())
    }

    fn stream_back(
        &mut self,
        p: &Producer<'_>,
        header: BlockId,
        mut args: Args,
        types: impl Iterator<Item = Repr>,
    ) {
        if p.skip.is_some() {
            self.end(End::Jump(BlockId::new(6), args), true);
            self.start(types);
            args = self.ssa.arguments(self.ssa.blocks[6].params());
        }
        self.end(End::Jump(header, args), true);
    }

    fn read_fields(
        &mut self,
        p: &Producer<'_>,
        r: &Reader<'_>,
        make: &mut [Val],
        read: &mut [Val],
    ) -> Option<()> {
        let mut live = vec![false; r.f.repr.len()];
        for &v in r.next {
            live[v.index()] = true;
        }
        for &(v, inst) in r.f.run().rev() {
            if live[v.index()] {
                if let Inst::Read(_, _, n) = inst {
                    let x = *p.fields.get(usize::from(n))?;
                    if x == Val::NONE {
                        return None;
                    }
                    read[v.index()] = self.scalar(p.f, x, make)?;
                } else {
                    inst.inputs(r.f.operands, |x| live[x.index()] = true);
                }
            }
        }
        Some(())
    }
}
