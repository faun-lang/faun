//! Group related numeric values into octagons.
//!
//! Closing one octagon over an entire body would take cubic time, so unrelated
//! values use independent intervals.

use super::facts::{Operation, SequenceOperation};
use super::numeric::{
    Arm, Block, Built, Call, CallRecognition, Field, FieldBinding, Function, Kind, Site, Statement,
    Term, Test, Var,
};

/// Larger packs would make relational closure too expensive.
const PACK: usize = 96;

pub(super) type Place = Option<(usize, usize)>;

#[derive(Clone, Debug, Default)]
pub(super) struct Layout {
    places: Vec<Place>,
    pub sizes: Vec<usize>,
}

impl Layout {
    pub(super) fn place(&self, site: Site) -> Place {
        self.places.get(site).copied().flatten()
    }

    pub(super) fn relates_parameters(&self, params: usize) -> bool {
        let mut seen = vec![false; self.sizes.len()];
        self.places
            .iter()
            .take(params)
            .flatten()
            .any(|&(pack, _)| std::mem::replace(&mut seen[pack], true))
    }
}

pub(super) fn layout(
    function: &Function,
    body: &Block,
    (id, round, recursive): (usize, &[usize], bool),
    functions: &[Function],
) -> Layout {
    let params = function.counts.len();
    let mut found = Relating {
        id,
        round,
        recursive,
        functions,
        constant: vec![false; params],
        scope: (0..params).collect(),
        sites: params,
        edges: Vec::new(),
        groups: Vec::new(),
        events: Vec::new(),
    };
    found.block(body);
    found.packs(params, &function.counts)
}

struct Relating<'a> {
    id: usize,
    round: &'a [usize],
    recursive: bool,
    functions: &'a [Function],
    /// Known constants need no relations.
    constant: Vec<bool>,
    scope: Vec<Site>,
    sites: usize,
    edges: Vec<(Site, Site)>,
    groups: Vec<Vec<Site>>,
    /// Events follow lexical order, and an exit drops all values since its
    /// matching mark.
    events: Vec<Event>,
}

#[derive(Clone, Copy)]
enum Event {
    Defined(Site),
    Mark,
    Release,
}

impl Relating<'_> {
    fn bind(&mut self, site: Site, constant: bool) {
        self.events.push(Event::Defined(site));
        self.scope.push(site);
        self.constant.push(constant);
        self.sites = self.sites.max(site + 1);
    }

    fn block(&mut self, block: &Block) {
        self.events.push(Event::Mark);
        let level = self.constant.len();
        for Statement { site, term } in &block.statements {
            let constant = self.term(term, Some(*site));
            self.bind(*site, constant);
        }
        self.term(&block.tail, None);
        self.constant.truncate(level);
        self.scope.truncate(level);
        self.events.push(Event::Release);
    }

    fn value(&self, var: Var) -> Option<Site> {
        (!self.constant[var]).then(|| self.scope[var])
    }

    fn edge(&mut self, derived: Site, from: Var) {
        if let Some(from) = self.value(from) {
            self.edges.push((derived, from));
        }
    }

    fn group(&mut self, vars: impl IntoIterator<Item = Var>) {
        let group: Vec<Site> = vars.into_iter().filter_map(|var| self.value(var)).collect();
        if !group.is_empty() {
            self.groups.push(group);
        }
    }

    fn term(&mut self, term: &Term, site: Option<Site>) -> bool {
        match &term.kind {
            Kind::Copy(from) => {
                if let Some(site) = site {
                    self.edge(site, *from);
                }
                self.constant[*from]
            }
            Kind::Const { .. } => true,
            Kind::Build { args, built, .. } => {
                let from = match built {
                    Built::Wrap => Some(0),
                    Built::Step(rest) | Built::Push(rest) => Some(*rest),
                    Built::Empty | Built::Tag(_) => None,
                };
                if let (Some(site), Some(from)) = (site, from) {
                    self.edge(site, args[from]);
                }
                false
            }
            Kind::Call(Call {
                callee,
                args,
                recognition,
                ..
            }) => {
                self.call(*callee, args, recognition, site);
                false
            }
            Kind::Match { on, arms, .. } => {
                for arm in arms {
                    self.arm(*on, arm);
                }
                false
            }
        }
    }

    fn arm(&mut self, on: Var, arm: &Arm) {
        self.events.push(Event::Mark);
        let level = self.constant.len();
        for &FieldBinding { site, field } in &arm.fields {
            self.bind(site, false);
            let stepped = matches!(field, Field::Rest)
                || matches!((arm.test, field), (Test::Wrapper, Field::Whole));
            if stepped && let Some(from) = self.value(on) {
                self.edges.push((site, from));
            }
        }
        self.block(&arm.body);
        self.constant.truncate(level);
        self.scope.truncate(level);
        self.events.push(Event::Release);
    }

    fn call(
        &mut self,
        callee: usize,
        args: &[Var],
        recognized: &CallRecognition,
        site: Option<Site>,
    ) {
        let operation = recognized.arithmetic.map(|arithmetic| arithmetic.operation);
        let sequence = recognized.sequence;
        if matches!(
            operation,
            Some(Operation::Equals { .. } | Operation::LessThan { .. })
        ) {
            self.group(args.iter().copied());
        }
        let Some(site) = site else {
            return self.goes_round(callee, args);
        };
        let both = matches!(operation, Some(Operation::Add))
            || matches!(
                sequence,
                Some(
                    SequenceOperation::Prepend
                        | SequenceOperation::ReverseOnto
                        | SequenceOperation::Take
                )
            );
        let first = matches!(operation, Some(Operation::Monus))
            || matches!(
                sequence,
                Some(
                    SequenceOperation::Length
                        | SequenceOperation::Replace
                        | SequenceOperation::Append
                        | SequenceOperation::Drop
                )
            );
        if both || first {
            self.edge(site, args[0]);
        }
        if both {
            self.edge(site, args[1]);
        }
        self.goes_round(callee, args);
    }

    /// Recursive arguments need relations when they are stepped or compared as
    /// a group.
    fn goes_round(&mut self, callee: usize, args: &[Var]) {
        if self.recursive && self.round[callee] == self.round[self.id] {
            let counts = &self.functions[callee].counts;
            self.group(
                args.iter()
                    .zip(counts)
                    .filter(|&(_, &counts)| counts)
                    .map(|(&arg, _)| arg),
            );
        }
    }

    fn packs(self, params: usize, counts: &[bool]) -> Layout {
        let define = self.sites;
        let mut relevant = vec![false; define];
        for group in &self.groups {
            for &site in group {
                relevant[site] = true;
            }
        }
        loop {
            let mut changed = false;
            for &(derived, from) in &self.edges {
                if relevant[derived] && !relevant[from] {
                    relevant[from] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut packing = Packing::new(define);
        for group in &self.groups {
            for pair in group.windows(2) {
                packing.union(pair[0], pair[1]);
            }
        }
        // Group recursive counters so relations can persist between iterations.
        let related: Vec<Site> = (0..params)
            .filter(|&at| relevant[at] && counts[at])
            .collect();
        for pair in related.windows(2) {
            packing.union(pair[0], pair[1]);
        }
        for &(derived, from) in &self.edges {
            if relevant[derived] {
                packing.union(derived, from);
            }
        }
        let (pack_of, count) = packing.packs();
        let (places, sizes) = placed(&pack_of, count, params, &self.events);
        Layout { places, sizes }
    }
}

/// A set contains at most `PACK` values.
struct Packing {
    parent: Vec<usize>,
    size: Vec<usize>,
}

impl Packing {
    fn new(sites: usize) -> Self {
        Self {
            parent: (0..sites).collect(),
            size: vec![1; sites],
        }
    }

    fn find(&mut self, mut at: usize) -> usize {
        while self.parent[at] != at {
            self.parent[at] = self.parent[self.parent[at]];
            at = self.parent[at];
        }
        at
    }

    fn union(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        if a == b || self.size[a] + self.size[b] > PACK {
            return;
        }
        let (keep, join) = if self.size[a] >= self.size[b] {
            (a, b)
        } else {
            (b, a)
        };
        self.parent[join] = keep;
        self.size[keep] += self.size[join];
    }

    /// A singleton needs no relational pack.
    fn packs(mut self) -> (Vec<Option<usize>>, usize) {
        let sites = self.parent.len();
        let mut pack_of = vec![None; sites];
        let mut numbered = vec![usize::MAX; sites];
        let mut count = 0;
        for (site, pack) in pack_of.iter_mut().enumerate() {
            let root = self.find(site);
            if self.size[root] < 2 {
                continue;
            }
            if numbered[root] == usize::MAX {
                numbered[root] = count;
                count += 1;
            }
            *pack = Some(numbered[root]);
        }
        (pack_of, count)
    }
}

/// Sites with disjoint scopes can reuse positions.
fn placed(
    pack_of: &[Option<usize>],
    count: usize,
    params: usize,
    events: &[Event],
) -> (Vec<Place>, Vec<usize>) {
    let mut place = vec![None; pack_of.len()];
    let mut live = vec![0; count];
    let mut sizes = vec![0; count];
    let mut take = |site: usize, live: &mut Vec<usize>| {
        if let Some(pack) = pack_of[site] {
            place[site] = Some((pack, live[pack]));
            live[pack] += 1;
            sizes[pack] = sizes[pack].max(live[pack]);
        }
    };
    for site in 0..params {
        take(site, &mut live);
    }
    let mut marks: Vec<Vec<usize>> = Vec::new();
    for &event in events {
        match event {
            Event::Defined(site) => take(site, &mut live),
            Event::Mark => marks.push(live.clone()),
            Event::Release => live = marks.pop().expect("a mark for each release"),
        }
    }
    (place, sizes)
}
