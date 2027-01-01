//! A tail call that appends one item can pass the next state of the fold
//! instead. The loop also counts the items if its caller reads the length.
use super::{Args, Bin, BlockId, Body, End, Functions, Host, Inst, LARGE, Repr, Val, Writer, wide};
use crate::check::{FLAGS, INTS, MOST_WORDS};
use crate::ssa::FunId;

impl Repr {
    pub(super) fn streamable(self) -> bool {
        self.kind().is_some() || matches!(self.ty(), INTS..=FLAGS)
    }
}

impl Functions {
    pub(super) fn stream(&mut self, body: usize, at: usize, fold: FunId, list: Val) -> Option<()> {
        let f = self.all.get(body);
        let (v, Inst::Call(build, args)) = f.code[at - 1] else {
            return None;
        };
        let (result, _) = f.code[at];
        let arg = *f.args(args).last()?;
        if v != list || result != v + 1 || !matches!(f.op(arg)?, Inst::Literal(a,b) if a==b) {
            return None;
        }
        let (make, read) = (self.table[build.index()], self.table[fold.index()]);
        if !make.recursive || make.framed || read.framed || read.recursive {
            return None;
        }
        let make = self.all.get(wide(make.body));
        let read = self.all.get(wide(read.body));
        if make.code.len() + read.code.len() > LARGE || make.result()? != read.repr[0].owned() {
            return None;
        }
        let producer = make.producer(build)?;
        let reader = read.reader()?;
        let lengths = f
            .code
            .iter()
            .filter(|c| matches!(c.1, Inst::Length(x) if x==list))
            .count();
        if wide(f.read_counts()[list.index()]) != 1 + lengths {
            return None;
        }
        let mut worker = Writer::default();
        worker.stream(&producer, &reader, lengths != 0)?;
        let id = FunId::new(self.table.len());
        self.add(id.index(), &worker.ssa);
        let args = Args::new(args.range().start..args.range().end - 1);
        self.stream_call(body, at, list, Inst::Call(id, args), lengths != 0);
        Some(())
    }

    fn stream_call(&mut self, body: usize, at: usize, list: Val, call: Inst, count: bool) {
        let [values, _, code, ..] = self.all.start(body);
        let all = &mut self.all.all;
        let ops = &mut all.code[code..self.all.ends[body][2]];
        if count {
            all.repr[values + list.index()] = Repr::WORD;
            ops[at - 1].1 = call;
            ops[at].1 = Inst::Result(1);
            for (_, inst) in ops {
                if matches!(inst, Inst::Length(v) if *v==list) {
                    *inst = Inst::Binary(Bin::To, list, list);
                }
            }
        } else {
            all.repr[values + list.index()] = Repr::NUMERAL;
            ops[at - 1].1 = Inst::Num(0);
            ops[at].1 = call;
        }
    }
}

struct Producer<'a> {
    f: Body<'a>,
    test: Val,
    more: bool,
    next: &'a [Val],
    fields: [Val; MOST_WORDS],
}

struct Reader<'a> {
    f: Body<'a>,
    initial: Val,
    state: Val,
    next: Val,
    index: Val,
}

impl<'a> Body<'a> {
    fn op(self, v: Val) -> Option<Inst> {
        self.code.iter().find(|c| c.0 == v).map(|c| c.1)
    }

    fn offset(self, at: Val, index: Val, list: Val) -> bool {
        let repr = self.repr[list.index()];
        let width = repr.stride() / repr.unit();
        if width == 1 {
            return at == index;
        }
        matches!(self.op(at),Some(Inst::Binary(Bin::Mul,x,n)) if x==index && matches!(self.op(n),Some(Inst::Words(w,1)) if w==width))
    }

    fn producer(self, build: FunId) -> Option<Producer<'a>> {
        let [head, left, right, done] = self.blocks else {
            return None;
        };
        let End::Branch(test, a, b) = head.end else {
            return None;
        };
        let list = head.params().next_back()?;
        let answer = self.final_value()?;
        if (a.index(), b.index()) != (1, 2) || done.params().ne([answer]) || !done.code.is_empty() {
            return None;
        }
        let arm = |end| match end {
            End::Jump(to, x) if to.index() == 3 && x.len() == 1 => Some(self.args(x)[0]),
            _ => None,
        };
        let (yes, no) = (arm(left.end)?, arm(right.end)?);
        let (step, call) = if yes == list {
            (right, no)
        } else if no == list {
            (left, yes)
        } else {
            return None;
        };
        let &(result, Inst::Call(id, args)) = self.code[step.range()].last()? else {
            return None;
        };
        if result != call || id != build {
            return None;
        }
        let (&appended, next) = self.operands[args.range()].split_last()?;
        let fields = self.appended_fields(list, appended, call)?;
        Some(Producer {
            f: self,
            test,
            more: yes != list,
            next,
            fields,
        })
    }

    fn appended_fields(self, list: Val, appended: Val, call: Val) -> Option<[Val; MOST_WORDS]> {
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
                _ if v == appended || v == call => (),
                _ => return None,
            }
        }
        Some(fields)
    }

    fn reader(self) -> Option<Reader<'a>> {
        let [pre, head, step, _] = self.blocks else {
            return None;
        };
        let (Bin::Lt, index, len, a, b) = head.test(self.code)? else {
            return None;
        };
        let (End::Jump(to, start), End::Jump(back, next)) = (pre.end, step.end) else {
            return None;
        };
        let (&[zero, initial], &[advance, value]) = (self.args(start), self.args(next)) else {
            return None;
        };
        let state = index + 1;
        let list = Val::new(0);
        if self.arity() != 1
            || (to.index(), back.index(), a.index(), b.index()) != (1, 1, 2, 3)
            || head.params().ne([index, state])
            || !self.reads_item(list, index)
            || self.final_value()? != state
            || !matches!(self.op(zero), Some(Inst::Num(0)))
            || !matches!(self.op(len),Some(Inst::Length(v)) if v==list)
            || !matches!(self.op(advance),Some(Inst::Binary(Bin::Add,x,y)) if x==index && matches!(self.op(y),Some(Inst::Num(1))))
        {
            return None;
        }
        Some(Reader {
            f: self,
            initial,
            state,
            next: value,
            index,
        })
    }

    fn reads_item(self, list: Val, index: Val) -> bool {
        self.code.iter().all(|&(v, op)| {
            v != Val::NONE
                && match op {
                    Inst::Num(_) | Inst::Binary(..) | Inst::Length(_) | Inst::Words(..) => true,
                    Inst::Read(x, i, _) => x == list && self.offset(i, index, list),
                    _ => false,
                }
        })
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

    fn stream(&mut self, p: &Producer<'_>, r: &Reader<'_>, count: bool) -> Option<()> {
        let arity = p.next.len();
        let inputs = p.f.repr[..arity].iter().copied();
        let state = r.f.repr[r.state.index()];
        let mut make = vec![Val::NONE; p.f.repr.len()];
        let mut read = vec![Val::NONE; r.f.repr.len()];
        self.start(inputs.clone());
        let initial = self.scalar(r.f, r.initial, &mut read)?;
        let size = count.then(|| self.push(Inst::Num(0), Repr::WORD));
        let params = self
            .ssa
            .arguments((0..arity).map(Val::new).chain([initial]).chain(size));
        let header = BlockId::new(1);
        self.end(End::Jump(header, params), true);
        let first = self.start(inputs.chain([state]).chain(size.map(|_| Repr::WORD)));
        for (i, x) in make[..arity].iter_mut().enumerate() {
            *x = first + i;
        }
        self.stream_test(p, &mut make)?;
        let acc = first + arity;
        let index = size.map(|_| acc + 1);
        read[r.state.index()] = acc;
        if let Some(i) = index {
            read[r.index.index()] = i;
        }
        let next = self.append_step_of_fold(p, r, &mut make, &mut read)?;
        let size = index.map(|i| {
            let one = self.push(Inst::Num(1), Repr::WORD);
            self.push(Inst::Binary(Bin::Add, i, one), Repr::WORD)
        });
        let args = self.ssa.arguments(next.into_iter().chain(size));
        self.end(End::Jump(header, args), true);
        self.start(std::iter::empty());
        let out = self.ssa.arguments(index.into_iter().chain([acc]));
        self.end(End::Return(out), false);
        self.close();
        Some(())
    }

    fn stream_test(&mut self, p: &Producer<'_>, make: &mut [Val]) -> Option<()> {
        self.search_body(self.block());
        let test = self.scalar(p.f, p.test, make)?;
        let (step, done) = (BlockId::new(3), BlockId::new(4));
        self.end(
            if p.more {
                End::Branch(test, step, done)
            } else {
                End::Branch(test, done, step)
            },
            true,
        );
        self.start(std::iter::empty());
        Some(())
    }

    fn append_step_of_fold(
        &mut self,
        p: &Producer<'_>,
        r: &Reader<'_>,
        make: &mut [Val],
        read: &mut [Val],
    ) -> Option<Vec<Val>> {
        let mut next = vec![];
        for &x in p.next {
            next.push(self.scalar(p.f, x, make)?);
        }
        let mut live = vec![false; r.f.repr.len()];
        live[r.next.index()] = true;
        for &(v, inst) in r.f.code.iter().rev() {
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
        next.push(self.scalar(r.f, r.next, read)?);
        Some(next)
    }
}
