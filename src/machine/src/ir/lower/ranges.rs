//! Reads a decision over one natural as intervals, before its arms are lowered.

use barb::flow::reachable;
use barb::{Arm, Atom, Body, CtorId, Expr, ExprId, Operation};

use super::{Callee, Locals, LoweredValue, Lowering, ValueId};
use crate::ir::{Binary, Builder, Class, Offset, Width};

const END: u128 = u128::MAX;
const MAX_TESTS: usize = 24;

#[derive(Clone, Copy)]
struct Interval {
    start: u128,
    end: u128,
}

#[derive(Clone, Copy)]
struct Choice {
    start: u128,
    tag: CtorId,
}

#[derive(Clone)]
enum Read {
    Number(u64),
    Tags(Vec<Choice>),
}

impl Read {
    fn tag(tag: CtorId) -> Self {
        Self::Tags(vec![Choice { start: 0, tag }])
    }
}

#[derive(Clone, Copy)]
pub(super) struct Leaf {
    pub(super) body: Body,
    pub(super) level: usize,
}

#[derive(Clone, Copy)]
pub(super) struct Segment {
    pub(super) start: u128,
    pub(super) leaf: Leaf,
}

pub(super) struct Search {
    pub(super) subject: ValueId,
    pub(super) segments: Vec<Segment>,
    pub(super) first_split: Option<usize>,
}

struct ReadDecision<'a, 'b> {
    lower: &'a Lowering<'b>,
    base: usize,
    subject: Option<usize>,
    bindings: Vec<Read>,
    budget: usize,
    tests: usize,
    has_order: bool,
    segments: Vec<Segment>,
}

pub(super) fn search(
    lower: &Lowering<'_>,
    b: &mut Builder,
    body: Body,
    locals: &Locals,
) -> Option<Search> {
    // On the 6502, the probes took more cycles and more bytes with this search.
    if lower.arithmetic().bits() < 32
        || body.bindings.is_empty()
        || !matches!(lower.barb.expr(body.tail), Expr::Match(..))
    {
        return None;
    }
    let base = locals.len();
    let mut read = ReadDecision {
        lower,
        base,
        subject: None,
        bindings: Vec::new(),
        budget: 192,
        tests: 0,
        has_order: false,
        segments: Vec::new(),
    };
    let (choices, arms) = read.question(body, MAX_TESTS)?;
    if let Some(table) = read.table(b, locals, &choices, &arms) {
        return Some(table);
    }
    read.branches(
        &choices,
        arms,
        &[Interval { start: 0, end: END }],
        MAX_TESTS,
    )?;
    let Some(LoweredValue::One(subject)) = locals[read.subject?].as_ref() else {
        return None;
    };
    read.finish(b, *subject)
}

impl ReadDecision<'_, '_> {
    fn finish(mut self, b: &Builder, subject: ValueId) -> Option<Search> {
        if !self.has_order || self.tests < 3 || !b.class(subject).is_number() {
            return None;
        }
        self.segments.sort_unstable_by_key(|segment| segment.start);
        let bounds = b.class(subject).facts().unwrap_or(barb::Bounds::ANY);
        if bounds.is_nothing() {
            return None;
        }
        let (low, end) = (
            u128::from(bounds.low),
            bounds.high.map_or(END, |n| u128::from(n) + 1),
        );
        let first = self
            .segments
            .partition_point(|segment| segment.start <= low)
            - 1;
        let last = self.segments.partition_point(|segment| segment.start < end);
        let mut segments = self.segments[first..last].to_vec();
        segments
            .dedup_by(|right, left| self.lower.same_range_arm(left.leaf, right.leaf, self.base));
        if segments.len() < 2 || segments.len() > self.tests + 1 {
            return None;
        }
        let first_split = (end != END && (segments[1].start - low) * 2 >= end - low).then_some(1);
        Some(Search {
            subject,
            segments,
            first_split,
        })
    }

    fn decision(&mut self, body: Body, within: &[Interval], remaining: usize) -> Option<()> {
        let level = self.base + self.bindings.len();
        let Some((choices, arms)) = self.question(body, remaining) else {
            return self.leaf(Leaf { body, level }, within);
        };
        self.branches(&choices, arms, within, remaining)?;
        self.bindings.truncate(level - self.base);
        Some(())
    }

    // A test of a byte with several separate ranges can choose its arm with one
    // load from a table. Only the test is known to be pure. Both arm bodies
    // stay behind the branch, with their effects and their calls back into the
    // loop.
    fn table(
        &self,
        b: &mut Builder,
        locals: &Locals,
        choices: &[Choice],
        arms: &[Arm; 2],
    ) -> Option<Search> {
        if choices.len() < 5 || choices.last()?.start > u128::from(u8::MAX) {
            return None;
        }
        let Some(LoweredValue::One(subject)) = locals[self.subject?].as_ref() else {
            return None;
        };
        let level = self.base + self.bindings.len();
        if !b.class(*subject).fits(Class::fixed(8), b.word())
            || arms
                .iter()
                .any(|arm| self.reads_removed(arm.body, self.base..level))
        {
            return None;
        }
        let mut bytes = [0u8; 256];
        for choice in choices {
            bytes[usize::try_from(choice.start).ok()?..].fill(u8::from(choice.tag == arms[1].ctor));
        }
        let subject = self.lookup(b, *subject, bytes);
        let segments = (0..)
            .zip(arms)
            .map(|(start, &Arm { body, .. })| Segment {
                start,
                leaf: Leaf { body, level },
            })
            .collect();
        Some(Search {
            subject,
            segments,
            first_split: None,
        })
    }

    fn lookup(&self, b: &mut Builder, subject: ValueId, bytes: [u8; 256]) -> ValueId {
        let data = *self
            .lower
            .byte_tables
            .borrow_mut()
            .entry(bytes)
            .or_insert_with(|| b.data(&bytes));
        let addr = b.address_of(data);
        let base = b.convert(Class::Word, addr);
        let index = b.convert(Class::Word, subject);
        let ptr = b.binary(Binary::Add, base, index);
        let at = b.convert(Class::Address, ptr);
        b.load(Width::Byte, at, Offset::Bytes(0))
    }

    fn branches(
        &mut self,
        choices: &[Choice],
        arms: [Arm; 2],
        within: &[Interval],
        remaining: usize,
    ) -> Option<()> {
        let limit = within.len() + choices.len();
        if limit > MAX_TESTS || self.tests > MAX_TESTS {
            return None;
        }
        // `within` already leaves out what earlier decisions sent to another
        // arm.
        for arm in arms {
            let reached = intersect(within, choices, arm.ctor);
            if !reached.is_empty() {
                self.decision(arm.body, &reached, remaining - 1)?;
            }
        }
        Some(())
    }

    fn question(&mut self, body: Body, remaining: usize) -> Option<(Vec<Choice>, [Arm; 2])> {
        let Expr::Match(on, arms) = self.lower.barb.expr(body.tail) else {
            return None;
        };
        // Other code skips an arm that the facts rule out. A search lowers
        // every arm it contains, so it must not include such an arm.
        let bounds = self.lower.facts.scrutinee_bounds(body.tail);
        if reachable(self.lower.barb, arms, bounds).count() < 2 {
            return None;
        }
        let arms = self.arms(arms)?;
        let (level, tests, subject, has_order) = (
            self.bindings.len(),
            self.tests,
            self.subject,
            self.has_order,
        );
        let choices = self.bind(body, remaining).and_then(|()| self.tags(on));
        if let Some(choices) = choices
            && choices
                .iter()
                .all(|choice| arms.iter().any(|arm| arm.ctor == choice.tag))
        {
            return Some((choices, arms));
        }
        self.bindings.truncate(level);
        self.tests = tests;
        self.subject = subject;
        self.has_order = has_order;
        None
    }

    fn leaf(&mut self, leaf: Leaf, within: &[Interval]) -> Option<()> {
        // Several intervals can share this leaf only if lowering it emits no
        // work.
        if within.len() > 1 && !self.is_trivial(leaf.body) {
            return None;
        }
        if self.segments.len() + within.len() > MAX_TESTS
            || (self.base < leaf.level && self.reads_removed(leaf.body, self.base..leaf.level))
        {
            return None;
        }
        self.segments.extend(within.iter().map(|span| Segment {
            start: span.start,
            leaf,
        }));
        Some(())
    }

    fn is_trivial(&self, body: Body) -> bool {
        if !body.bindings.is_empty() {
            return false;
        }
        let program = self.lower.barb;
        match program.expr(body.tail) {
            Expr::Atom(_) => true,
            Expr::Static(value) => program
                .fields(program.constant(value).constructor())
                .is_empty(),
            Expr::Con(_, fields) => fields.is_empty(),
            _ => false,
        }
    }

    fn reads_removed(&self, body: Body, removed: std::ops::Range<usize>) -> bool {
        let program = self.lower.barb;
        let mut pending = vec![body];
        while let Some(body) = pending.pop() {
            for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
                let atoms = match program.expr(expr) {
                    Expr::Atom(atom) => reads_level(atom, &removed),
                    Expr::Call(_, atoms) | Expr::Con(_, atoms) => program
                        .atoms(atoms)
                        .iter()
                        .any(|&atom| reads_level(atom, &removed)),
                    Expr::Match(atom, arms) => {
                        pending.extend(program.arms(arms).iter().map(|arm| arm.body));
                        reads_level(atom, &removed)
                    }
                    Expr::Static(_) => false,
                };
                if atoms {
                    return true;
                }
            }
        }
        false
    }

    fn arms(&self, arms: barb::Range) -> Option<[Arm; 2]> {
        let &[one, two] = self.lower.barb.arms(arms) else {
            return None;
        };
        [one, two]
            .iter()
            .all(|arm| self.lower.barb.fields(arm.ctor).is_empty())
            .then_some([one, two])
    }

    fn bind(&mut self, body: Body, remaining: usize) -> Option<()> {
        let bindings = self.lower.barb.bindings(body.bindings);
        if remaining == 0 || bindings.len() > MAX_TESTS {
            return None;
        }
        for &expr in bindings {
            let read = self.expression(expr, remaining - 1)?;
            self.bindings.push(read);
        }
        Some(())
    }

    fn expression(&mut self, expr: ExprId, remaining: usize) -> Option<Read> {
        self.budget = self.budget.checked_sub(1)?;
        let program = self.lower.barb;
        match program.expr(expr) {
            Expr::Atom(atom) => self.binding(atom).cloned(),
            Expr::Static(value) => {
                let known = program.constant(value);
                let scalar = barb::single_field_constant(program, known);
                match scalar.view() {
                    barb::ConstantView::Natural(number) => {
                        Some(Read::Number(number.try_u64().ok()?))
                    }
                    _ if program.fields(known.constructor()).is_empty() => {
                        Some(Read::tag(known.constructor()))
                    }
                    _ => None,
                }
            }
            Expr::Con(ctor, fields) if fields.is_empty() => Some(Read::tag(ctor)),
            Expr::Call(function, args) => {
                if self.lower.facts.float_comparison(expr).is_some() {
                    return None;
                }
                self.compare(function, program.atoms(args))
            }
            Expr::Match(on, arms) => {
                let (choices, [a, b]) = (self.tags(on)?, self.arms(arms)?);
                let a = (a.ctor, self.result(a.body, remaining)?);
                let b = (b.ctor, self.result(b.body, remaining)?);
                Some(Read::Tags(select(&choices, &[a, b])?))
            }
            Expr::Con(..) => None,
        }
    }

    fn result(&mut self, body: Body, remaining: usize) -> Option<Vec<Choice>> {
        let level = self.bindings.len();
        let result = self
            .bind(body, remaining)
            .and_then(|()| self.expression(body.tail, remaining - 1));
        self.bindings.truncate(level);
        let Read::Tags(choices) = result? else {
            return None;
        };
        Some(choices)
    }

    fn binding(&self, Atom(local): Atom) -> Option<&Read> {
        self.bindings.get(local.index().checked_sub(self.base)?)
    }

    fn tags(&self, atom: Atom) -> Option<Vec<Choice>> {
        let Read::Tags(choices) = self.binding(atom)? else {
            return None;
        };
        Some(choices.clone())
    }

    fn compare(&mut self, function: barb::FnId, args: &[Atom]) -> Option<Read> {
        let &[left, right] = args else { return None };
        let Callee::Instruction(operation) = self.lower.callees[function.index()] else {
            return None;
        };
        let number = |atom| match self.binding(atom) {
            Some(&Read::Number(number)) => Some(u128::from(number)),
            _ => None,
        };
        let (subject, point, constant_left) = match (number(left), number(right)) {
            (Some(point), None) => (right.0.index(), point, true),
            (None, Some(point)) => (left.0.index(), point, false),
            _ => return None,
        };
        if subject >= self.base || self.subject.is_some_and(|old| old != subject) {
            return None;
        }
        let choices = match operation {
            Operation::LessThan { yes, no } if constant_left => {
                self.has_order = true;
                choices(no, [(point + 1, yes)])
            }
            Operation::LessThan { yes, no } => {
                self.has_order = true;
                choices(yes, [(point, no)])
            }
            Operation::Equals { yes, no } => choices(no, [(point, yes), (point + 1, no)]),
            _ => return None,
        };
        self.subject = Some(subject);
        self.tests += 1;
        Some(Read::Tags(choices))
    }
}

fn reads_level(Atom(local): Atom, removed: &std::ops::Range<usize>) -> bool {
    removed.contains(&local.index())
}

fn choices(first: CtorId, changes: impl IntoIterator<Item = (u128, CtorId)>) -> Vec<Choice> {
    let mut result = vec![Choice {
        start: 0,
        tag: first,
    }];
    for (start, tag) in changes {
        let last = result.last_mut().expect("the first choice");
        if last.start == start {
            last.tag = tag;
        } else if last.tag != tag {
            result.push(Choice { start, tag });
        }
    }
    result
}

fn select(test: &[Choice], arms: &[(CtorId, Vec<Choice>); 2]) -> Option<Vec<Choice>> {
    let mut cuts: Vec<_> = test
        .iter()
        .chain(arms.iter().flat_map(|(_, arm)| arm))
        .map(|choice| choice.start)
        .collect();
    cuts.sort_unstable();
    cuts.dedup();
    if cuts.len() > MAX_TESTS {
        return None;
    }
    let tag = |choices: &[Choice], point| {
        choices[choices.partition_point(|choice| choice.start <= point) - 1].tag
    };
    let changes = cuts
        .into_iter()
        .map(|point| {
            let (_, arm) = arms.iter().find(|(ctor, _)| *ctor == tag(test, point))?;
            Some((point, tag(arm, point)))
        })
        .collect::<Option<Vec<_>>>()?;
    Some(choices(changes[0].1, changes))
}

fn intersect(spans: &[Interval], choices: &[Choice], take: CtorId) -> Vec<Interval> {
    let mut result = Vec::new();
    for (at, choice) in choices.iter().enumerate() {
        if choice.tag != take {
            continue;
        }
        let end = choices.get(at + 1).map_or(END, |next| next.start);
        for span in spans {
            let start = span.start.max(choice.start);
            let end = span.end.min(end);
            if start < end {
                result.push(Interval { start, end });
            }
        }
    }
    result
}
