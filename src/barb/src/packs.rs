//! Group the numbers of a function into packs of related values.
//!
//! The solver tracks relations, such as `a <= b`, only within a pack. Doing it
//! for a whole body would take time cubic in the number of values. Numbers
//! outside a pack only have their own ranges.

use super::Bounds;
use super::facts::{Operation, SequenceOperation};
use super::numeric::{
    Arm, Block, Built, Call, CallRecognition, Field, FieldBinding, Function, Kind, Site, Statement,
    Term, Test, Var,
};

/// The maximum number of values in a pack. Relating more would take too long.
pub(super) const PACK: usize = 96;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct PackPosition {
    pub pack: usize,
    pub slot: usize,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Layout {
    places: Vec<Option<PackPosition>>,
    pub sizes: Vec<usize>,
    /// Whether at least two parameters share a pack.
    pub relates_parameters: bool,
    /// The parameters that are lists, with the bounds of their lengths.
    pub lists: Vec<(Var, Bounds)>,
}

impl Layout {
    pub(super) fn place(&self, site: Site) -> Option<PackPosition> {
        self.places.get(site).copied().flatten()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Recursion {
    Recursive,
    Acyclic,
}

pub(super) struct LayoutContext<'a> {
    pub id: usize,
    pub rounds: &'a [usize],
    pub recursion: Recursion,
    pub result_parameters: &'a [Option<Var>],
}

#[derive(Clone, Copy)]
enum Value {
    Constant,
    Runtime(Site),
}

struct Dependency {
    derived: Site,
    source: Site,
}

pub(super) fn layout(
    function: &Function,
    body: &Block,
    context: LayoutContext<'_>,
    functions: &[Function],
) -> Layout {
    let params = function.counts.len();
    let mut found = Relating {
        context,
        functions,
        scope: (0..params).map(Value::Runtime).collect(),
        sites: params,
        edges: Vec::new(),
        groups: Vec::new(),
        events: Vec::new(),
    };
    found.block(body);
    found.packs(params, &function.counts)
}

struct Relating<'a> {
    context: LayoutContext<'a>,
    functions: &'a [Function],
    /// The value of each local in scope. Known constants need no relations.
    scope: Vec<Value>,
    sites: usize,
    edges: Vec<Dependency>,
    groups: Vec<Vec<Site>>,
    /// The definitions in program order, with a mark where each scope starts
    /// and a release where it ends.
    events: Vec<Event>,
}

#[derive(Clone, Copy)]
enum Event {
    Defined(Site),
    Mark,
    Release,
}

impl Relating<'_> {
    fn bind(&mut self, site: Site, value: Value) {
        self.events.push(Event::Defined(site));
        self.scope.push(value);
        self.sites = self.sites.max(site + 1);
    }

    fn block(&mut self, block: &Block) {
        self.events.push(Event::Mark);
        let level = self.scope.len();
        for Statement { site, term } in &block.statements {
            let value = self.term(term, Some(*site));
            self.bind(*site, value.expect("a statement binds a value"));
        }
        self.term(&block.tail, None);
        self.scope.truncate(level);
        self.events.push(Event::Release);
    }

    fn value(&self, var: Var) -> Option<Site> {
        match self.scope[var] {
            Value::Constant => None,
            Value::Runtime(site) => Some(site),
        }
    }

    fn edge(&mut self, derived: Site, from: Var) {
        if let Some(from) = self.value(from) {
            self.edges.push(Dependency {
                derived,
                source: from,
            });
        }
    }

    fn group(&mut self, vars: impl IntoIterator<Item = Var>) {
        let group: Vec<Site> = vars.into_iter().filter_map(|var| self.value(var)).collect();
        if !group.is_empty() {
            self.groups.push(group);
        }
    }

    fn term(&mut self, term: &Term, site: Option<Site>) -> Option<Value> {
        match &term.kind {
            Kind::Copy(from) => {
                if let Some(site) = site {
                    self.edge(site, *from);
                }
                site.map(|site| match self.scope[*from] {
                    Value::Constant => Value::Constant,
                    Value::Runtime(_) => Value::Runtime(site),
                })
            }
            Kind::Const { .. } => site.map(|_| Value::Constant),
            Kind::Build { args, built, .. } => {
                let from = match built {
                    Built::Wrap => Some(0),
                    Built::Step(rest) | Built::Push(rest) => Some(*rest),
                    Built::Empty | Built::Tag(_) => None,
                };
                if let (Some(site), Some(from)) = (site, from) {
                    self.edge(site, args[from]);
                }
                site.map(Value::Runtime)
            }
            Kind::Call(Call {
                callee,
                args,
                recognition,
                ..
            }) => {
                self.call(*callee, args, recognition, site);
                site.map(Value::Runtime)
            }
            Kind::Match { on, arms, .. } => {
                self.branches(*on, arms, site);
                site.map(Value::Runtime)
            }
        }
    }

    fn branches(&mut self, on: Var, arms: &[Arm], site: Option<Site>) {
        // If both arms return a local, as in a minimum or maximum, the result
        // is related to both.
        if let Some(site) = site
            && let [first, second] = arms
            && let (Kind::Copy(a), Kind::Copy(b)) = (&first.body.tail.kind, &second.body.tail.kind)
            && (*a).max(*b) < self.scope.len()
        {
            self.edge(site, *a);
            self.edge(site, *b);
        }
        for arm in arms {
            self.arm(on, arm);
        }
    }

    fn arm(&mut self, on: Var, arm: &Arm) {
        self.events.push(Event::Mark);
        let level = self.scope.len();
        for &FieldBinding { site, field, .. } in &arm.fields {
            self.bind(site, Value::Runtime(site));
            let stepped = matches!(field, Field::Rest)
                || matches!((arm.test, field), (Test::Wrapper, Field::Whole));
            if stepped && let Some(from) = self.value(on) {
                self.edges.push(Dependency {
                    derived: site,
                    source: from,
                });
            }
        }
        self.block(&arm.body);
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
        let indexed = matches!(
            sequence,
            Some(SequenceOperation::Drop | SequenceOperation::Replace)
        );
        let compared = matches!(
            operation,
            Some(Operation::Equals { .. } | Operation::LessThan { .. })
        );
        if compared || indexed {
            self.group(args.iter().take(2).copied());
        }
        let Some(site) = site else {
            return self.goes_round(callee, args);
        };
        let both = matches!(operation, Some(Operation::Add))
            || matches!(operation, Some(Operation::Mul))
            || matches!(
                sequence,
                Some(
                    SequenceOperation::Prepend
                        | SequenceOperation::ReverseOnto
                        | SequenceOperation::Take
                )
            );
        let first = indexed
            || matches!(operation, Some(Operation::Monus))
            || matches!(
                sequence,
                Some(SequenceOperation::Length | SequenceOperation::Append)
            );
        for &arg in args.iter().take(if both { 2 } else { usize::from(first) }) {
            self.edge(site, arg);
        }
        if matches!(sequence, Some(SequenceOperation::Length)) {
            // A list's length may be passed with the list to a function that
            // reads by index. Relating the two shows that the index is in
            // range.
            self.groups.push(vec![site]);
        }
        self.direct_call(callee, args, operation, site);
        self.goes_round(callee, args);
    }

    fn direct_call(
        &mut self,
        callee: usize,
        args: &[Var],
        operation: Option<Operation>,
        site: Site,
    ) {
        match operation {
            Some(Operation::Mod) => self.edge(site, args[1]),
            Some(Operation::Div) if self.value(args[1]).is_none() => self.edge(site, args[0]),
            None if let Some(Some(param)) = self.context.result_parameters.get(callee) => {
                self.edge(site, args[*param]);
                if matches!(
                    self.functions[callee].evaluation,
                    super::numeric::Evaluation::Capped(_)
                ) {
                    // This length was checked against a limit, so it can bound
                    // a counter in another function.
                    self.groups.push(vec![site]);
                }
            }
            _ => {}
        }
    }

    /// Relates the counting arguments of a recursive call, because they may be
    /// stepped or compared together.
    fn goes_round(&mut self, callee: usize, args: &[Var]) {
        let LayoutContext {
            id,
            rounds,
            recursion,
            ..
        } = self.context;
        if recursion == Recursion::Recursive && rounds[callee] == rounds[id] {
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
        // A value is bound before it is read, so one backward pass over the
        // dependencies marks every source.
        for &Dependency { derived, source } in self.edges.iter().rev() {
            relevant[source] |= relevant[derived];
        }
        let mut packing = Packing::new(define);
        for group in &self.groups {
            for pair in group.windows(2) {
                packing.union(pair[0], pair[1]);
            }
        }
        // Parameters that count share a pack, so their relations are kept
        // between iterations.
        let related: Vec<Site> = (0..params)
            .filter(|&at| relevant[at] && counts[at])
            .collect();
        for pair in related.windows(2) {
            packing.union(pair[0], pair[1]);
        }
        for &Dependency { derived, source } in &self.edges {
            if relevant[derived] {
                packing.union(derived, source);
            }
        }
        placed(&packing.packs(), params, &self.events)
    }
}

/// Disjoint sets of sites. No set gets more than `PACK` members.
struct Packing {
    parent: Vec<usize>,
    size: Vec<usize>,
}

struct NumberedPacks {
    pack_of: Vec<Option<usize>>,
    count: usize,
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

    /// Numbers the sets. A site alone in its set gets no pack, because it has
    /// nothing to relate to.
    fn packs(mut self) -> NumberedPacks {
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
        NumberedPacks { pack_of, count }
    }
}

/// Assigns each site a position in its pack. Sites that are never in scope
/// together can share one.
fn placed(
    NumberedPacks { pack_of, count }: &NumberedPacks,
    params: usize,
    events: &[Event],
) -> Layout {
    let mut places = vec![None; pack_of.len()];
    let mut live = vec![0; *count];
    let mut sizes = vec![0; *count];
    let mut take = |site: usize, live: &mut Vec<usize>| {
        if let Some(pack) = pack_of[site] {
            places[site] = Some(PackPosition {
                pack,
                slot: live[pack],
            });
            live[pack] += 1;
            sizes[pack] = sizes[pack].max(live[pack]);
        }
    };
    for site in 0..params {
        take(site, &mut live);
    }
    let relates_parameters = live.iter().any(|&n| n > 1);
    let mut marks: Vec<Vec<usize>> = Vec::new();
    for &event in events {
        match event {
            Event::Defined(site) => take(site, &mut live),
            Event::Mark => marks.push(live.clone()),
            Event::Release => live = marks.pop().expect("a mark for each release"),
        }
    }
    Layout {
        places,
        sizes,
        relates_parameters,
        lists: Vec::new(),
    }
}
