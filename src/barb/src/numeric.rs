//! [`extract`] projects Barb into a numeric IR for range analysis.
//!
//! The projection avoids traversing full Barb bodies on each recursive pass.
//! The solver reports results by the original Barb term.
//! Sibling arms can reuse scope indices while defining different values.

use std::rc::Rc;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::facts::{Operation, Recognised, SequenceOperation};
use super::model::{Body, CtorId, Expr, ExprId, FnId, TypeId};
use super::program::Program;
use super::{Shape, shape, single_field};
use crate::Bounds;

/// Parameters occupy the first positions in scope.
pub(super) type Var = usize;

/// Sites distinguish values that share a scope index across arms.
pub(super) type Site = usize;

#[derive(Debug, Default)]
pub(super) struct Numeric {
    pub functions: Vec<Function>,
    pub slots: usize,
    /// External values use assumed field bounds before the solver runs.
    pub outside: Vec<SlotBounds>,
    /// A divisor minus one is a widening threshold for its remainder.
    pub divisors: Vec<u64>,
    /// An equality test gives a widening threshold to the parameter it checks.
    pub tested: Vec<ParameterTest>,
    pub length: Option<Bounds>,
    pub sequence_params: Vec<(usize, usize)>,
    pub result_length_limits: Vec<Option<u64>>,
    pub slices: Vec<Vec<super::ReturnedPiece>>,
    pub returned_lengths: Vec<super::returned_lengths::Lengths>,
    pub list_elements: super::list_elements::ListElements,
    /// The exclusive upper bound and success tag of an exhaustive element test.
    pub all_below: Vec<Option<(u64, u64)>>,
    pub text_lengths: bool,
    pub external_records: Vec<Option<ConstructorBounds>>,
    pub growth: Vec<Option<super::ranges::growth::Growth>>,
    pub reductions: Vec<Vec<super::ranges::sums::Reduction>>,
    /// The limit applies if length arithmetic fits in the target word.
    pub pushed: Option<Bounds>,
    /// The solver indexes its findings by Barb term.
    pub terms: usize,
}

#[derive(Debug)]
pub(super) struct Function {
    /// Only counts, numbers and lengths participate in relations.
    pub counts: Vec<bool>,
    /// This field is set only for the entry function.
    pub entry_inputs: Option<Vec<Bounds>>,
    pub evaluation: Evaluation,
}

#[derive(Debug)]
pub(super) enum Evaluation {
    Body(Block),
    Known(Bounds),
    /// The first argument, capped at the given bounds: a forwarded list
    /// length, or a natural converted to another natural type.
    Capped(Bounds),
    /// The comparison's true tag comes first.
    Operation(Operation, ComparisonTags),
}

#[derive(Debug, Default)]
pub(super) struct Block {
    pub statements: Vec<Statement>,
    pub tail: Term,
}

/// Each statement binds the next scope index.
#[derive(Debug)]
pub(super) struct Statement {
    pub site: Site,
    pub term: Term,
}

/// Results are recorded against the original Barb term.
#[derive(Debug)]
pub(super) struct Term {
    pub expr: usize,
    pub kind: Kind,
}

impl Default for Term {
    fn default() -> Self {
        Self {
            expr: 0,
            kind: Kind::Copy(0),
        }
    }
}

#[derive(Debug)]
pub(super) enum Kind {
    Copy(Var),
    /// An exact constant can exceed the bounds representation.
    Const {
        value: Bounds,
        exact: Option<u128>,
        stores: Vec<SlotBounds>,
        /// Externally built fields revert to their assumed bounds.
        resets: Vec<SlotBounds>,
        /// The constructor precedes its field bounds.
        record: Option<ConstructorBounds>,
    },
    Build {
        ctor: usize,
        args: Vec<Var>,
        slots: usize,
        built: Built,
    },
    Call(Call),
    Match {
        on: Var,
        arms: Vec<Arm>,
        implications: MatchImplications,
    },
}

#[derive(Debug)]
pub(super) struct Call {
    pub callee: usize,
    pub args: Vec<Var>,
    pub recognition: CallRecognition,
    pub float: Option<FloatBounds>,
    pub count: Option<crate::BitCount>,
    /// The format the callee truncates patterns of, where it is the
    /// standard's truncation.
    pub truncation: Option<crate::float::Format>,
    pub exit: CallExit,
}

#[derive(Debug)]
pub(super) struct CallRecognition {
    pub arithmetic: Option<ArithmeticRecognition>,
    pub sequence: Option<SequenceOperation>,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct ArithmeticRecognition {
    pub operation: Operation,
    pub tags: ComparisonTags,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CallExit {
    Returns,
    Diverges,
}

#[derive(Debug)]
pub(super) enum Built {
    Wrap,
    /// An empty constructor contributes zero.
    Empty,
    /// A numeric step increases the rest by one.
    Step(usize),
    /// The length must respect [`Numeric::pushed`].
    Push(usize),
    Tag(u64),
}

#[derive(Clone, Copy, Debug)]
pub(super) struct SlotBounds {
    pub slot: usize,
    pub bounds: Bounds,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct ParameterTest {
    pub function: usize,
    pub parameter: usize,
    pub number: u64,
}

/// One more field through a pair of unary constructors, e.g. Ok(Pos(n)).
/// Fixed depth keeps recursive values from growing the abstract state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Payload {
    pub ctor: usize,
    pub field: Bounds,
}

impl Payload {
    fn constant(program: &Program, fields: &[super::Constant<'_>]) -> Option<Self> {
        let [value] = fields else { return None };
        let super::ConstantView::Constructor(inner) = value.view() else {
            return None;
        };
        let [field] = *inner.fields().as_slice() else {
            return None;
        };
        Some(Self {
            ctor: inner.constructor().index(),
            field: constant_bounds(program, field),
        })
    }
}

#[derive(Debug)]
pub(super) struct ConstructorBounds {
    pub payload: Option<Payload>,
    pub ctor: usize,
    pub fields: Vec<Bounds>,
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct ComparisonTags {
    pub yes: u64,
    pub no: u64,
}

#[derive(Debug)]
pub(super) struct FloatBounds {
    pub operation: crate::float::Float,
    pub pattern: Bounds,
    pub slots: Vec<usize>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum MatchImplications {
    Ignore,
    Track,
}

#[derive(Debug)]
pub(super) struct FieldBinding {
    pub site: Site,
    pub field: Field,
}

#[derive(Debug)]
pub(super) struct Arm {
    pub ctor: usize,
    pub test: Test,
    pub fields: Vec<FieldBinding>,
    pub body: Block,
}

#[derive(Debug, Clone, Copy)]
pub(super) enum Test {
    /// A wrapper imposes no test on its scrutinee.
    Wrapper,
    Empty,
    /// A step requires a count of at least one.
    Step(usize),
    Tag(u64),
}

#[derive(Debug, Clone, Copy)]
pub(super) enum Field {
    /// A wrapper's field contains the scrutinee.
    Whole,
    /// The rest is one less than the matched count.
    Rest,
    /// Known sequence elements can strengthen a slot's bounds.
    Slot {
        slot: usize,
        tags: Option<u64>,
        within: Option<Bounds>,
    },
}

#[expect(
    clippy::too_many_lines,
    reason = "every definition read, then what comes in from outside"
)]
pub(super) fn extract(
    program: &Program,
    recognised: &Recognised,
    assumed: &super::Assumed,
) -> Numeric {
    let entry = program.entry();
    let mut divisors = Vec::new();
    let mut tested = Vec::new();
    // Analysis uses target assumptions for externally constructed values.
    let mut seeds = super::external_bounds::Seeds::new(program);
    let functions = (0..program.functions().len())
        .map(|at| {
            let id = FnId::at(at);
            let params = program.params(id);
            let counts = params.iter().map(|&ty| counts(program, ty)).collect();
            let entry_inputs = (entry == id).then(|| {
                params
                    .iter()
                    .map(|&ty| seeds.value(ty, &super::ExternalValueBounds::Anything, "the entry"))
                    .collect()
            });
            let evaluation = match program.function(id).body() {
                // Allocation failure has no result because the program stops.
                None if super::split::never_returns(program, id) => {
                    Evaluation::Known(Bounds::NOTHING)
                }
                None if super::split::as_length(program, id) => {
                    Evaluation::Capped(assumed.forwarded_length_bound.unwrap_or(Bounds::ANY))
                }
                None => {
                    let result = program.function(id).result;
                    let external = assumed.external_result(program, id);
                    Evaluation::Known(seeds.value(result, external.bounds, external.name))
                }
                Some(_) if let Some(operation) = recognised.operations[at] => {
                    Evaluation::Operation(operation, tags(program, operation))
                }
                Some(_) if recognised.sequences[at] == Some(SequenceOperation::Length) => {
                    Evaluation::Known(assumed.length.unwrap_or(Bounds::ANY))
                }
                Some(_) if recognised.tags[at] == Some(super::TagConversion::Natural) => {
                    Evaluation::Capped(Bounds::ANY)
                }
                Some(body) => {
                    let mut reading = Reading {
                        program,
                        recognised,
                        tracks_implications: collect_tag_uses(
                            program,
                            body,
                            params.len(),
                            &recognised.operations,
                        ),
                        sites: params.len(),
                        known: vec![None; params.len()],
                        elements: vec![None; params.len()],
                        divisors: &mut divisors,
                        function: at,
                        params: params.len(),
                        tested: &mut tested,
                    };
                    Evaluation::Body(reading.block(body))
                }
            };
            Function {
                counts,
                entry_inputs,
                evaluation,
            }
        })
        .collect();
    divisors.sort_unstable();
    divisors.dedup();
    tested.sort_unstable();
    tested.dedup();
    Numeric {
        functions,
        slots: super::ranges::field_slots(program),
        outside: seeds.finish(),
        divisors,
        tested,
        length: assumed.length,
        sequence_params: Vec::new(),
        result_length_limits: Vec::new(),
        slices: Vec::new(),
        returned_lengths: Vec::new(),
        list_elements: super::list_elements::ListElements::default(),
        all_below: Vec::new(),
        text_lengths: false,
        external_records: Vec::new(),
        growth: Vec::new(),
        reductions: Vec::new(),
        pushed: assumed.forwarded_length_bound.and(assumed.length),
        terms: program.exprs_count(),
    }
}

fn tags(program: &Program, operation: Operation) -> ComparisonTags {
    match operation {
        Operation::Equals { yes, no } | Operation::LessThan { yes, no } => ComparisonTags {
            yes: u64::from(program.tag(yes)),
            no: u64::from(program.tag(no)),
        },
        _ => ComparisonTags::default(),
    }
}

/// Fields reachable from these types were constructed outside the analysis.
pub(super) fn unknown(program: &Program, roots: &[TypeId]) -> Vec<SlotBounds> {
    if roots.is_empty() {
        return Vec::new();
    }
    let mut seeds = super::external_bounds::Seeds::new(program);
    for &root in roots {
        seeds.anything(root);
    }
    seeds.finish()
}

impl Numeric {
    pub(super) fn read_external_records(&mut self, program: &Program, assumed: &super::Assumed) {
        let mut seeds = super::external_bounds::Seeds::new(program);
        self.external_records = program
            .function_ids()
            .map(|id| {
                let function = program.function(id);
                if function.body().is_some() {
                    return None;
                }
                let external = assumed.external_result(program, id);
                let super::ExternalValueBounds::Fields(fields) = external.bounds else {
                    return None;
                };
                let (super::TypeShape::Product { constructor }
                | super::TypeShape::Wrapper { constructor, .. }) =
                    super::type_shape(program, function.result)
                else {
                    return None;
                };
                let bounds = fields
                    .iter()
                    .zip(program.fields(constructor))
                    .map(|(field, &ty)| seeds.value(ty, field, external.name))
                    .collect();
                Some(ConstructorBounds {
                    ctor: constructor.index(),
                    payload: None,
                    fields: bounds,
                })
            })
            .collect();
    }

    pub(super) fn limit_sequences(&mut self, program: &Program) {
        // List parameters and results have buffers on the target. A
        // forwarded count need never build the list it represents.
        let Some(limit) = self.length.and_then(|bounds| bounds.high) else {
            return;
        };
        let sequence = |ty| {
            matches!(
                super::type_shape(program, ty),
                super::TypeShape::Sequence { .. }
            )
        };
        self.sequence_params.clear();
        self.result_length_limits.clear();
        for id in program.function_ids() {
            for (index, &ty) in program.params(id).iter().enumerate() {
                if sequence(ty) {
                    self.sequence_params.push((id.index(), index));
                }
            }
            let result = unwrapped(program, program.function(id).result);
            self.result_length_limits
                .push(sequence(result).then_some(limit));
        }
    }
}

/// Whether `ty` is one number, however many constructors wrap it.
pub(super) fn counts(program: &Program, ty: TypeId) -> bool {
    matches!(shape(program, unwrapped(program, ty)), Shape::Spine { .. })
}

fn unwrapped(program: &Program, mut ty: TypeId) -> TypeId {
    for _ in 0..program.types().len() {
        match single_field(program, ty) {
            Some(wrapper) => ty = wrapper.field,
            None => break,
        }
    }
    ty
}

fn tag_count(program: &Program, ty: TypeId) -> Option<u64> {
    (super::type_shape(program, ty) == super::TypeShape::Enumeration)
        .then(|| u64::try_from(program.ctors(ty).len()).expect("a count of constructors"))
}

/// The limit avoids inspecting long constant sequences element by element.
const ELEMENTS_READ: u64 = 4096;

struct Reading<'a> {
    program: &'a Program,
    recognised: &'a Recognised,
    tracks_implications: HashSet<ExprId>,
    sites: Site,
    known: Vec<Option<u128>>,
    /// Taking or dropping a prefix preserves known element bounds.
    elements: Vec<Option<Rc<Elements>>>,
    divisors: &'a mut Vec<u64>,
    function: usize,
    params: usize,
    tested: &'a mut Vec<ParameterTest>,
}

impl Reading<'_> {
    const fn site(&mut self) -> Site {
        self.sites += 1;
        self.sites - 1
    }

    fn block(&mut self, body: Body) -> Block {
        let level = self.known.len();
        let mut statements = Vec::new();
        for &binding in self.program.bindings(body.bindings) {
            let term = self.term(binding);
            let known = match &term.kind {
                Kind::Const { exact, .. } => *exact,
                Kind::Copy(from) => self.known[*from],
                _ => None,
            };
            let elements = self.elements_of(binding, &term.kind);
            let site = self.site();
            statements.push(Statement { site, term });
            self.known.push(known);
            self.elements.push(elements);
        }
        let tail = self.term(body.tail);
        self.known.truncate(level);
        self.elements.truncate(level);
        Block { statements, tail }
    }

    fn atoms(&self, args: super::Range) -> Vec<Var> {
        self.program
            .atoms(args)
            .iter()
            .map(|atom| atom.0.index())
            .collect()
    }

    fn term(&mut self, id: ExprId) -> Term {
        let kind = match self.program.expr(id) {
            Expr::Atom(atom) => Kind::Copy(atom.0.index()),
            Expr::Static(value) => self.constant(value),
            Expr::Con(ctor, args) => self.build(ctor, args),
            Expr::Call(called, args) => self.call(called, args),
            Expr::Match(scrutinee, arms) => Kind::Match {
                on: scrutinee.0.index(),
                arms: self
                    .program
                    .arms(arms)
                    .iter()
                    .map(|arm| {
                        let elements = self.elements[scrutinee.0.index()].clone();
                        self.arm(arm.ctor, arm.body, elements.as_deref())
                    })
                    .collect(),
                implications: if self.tracks_implications.contains(&id) {
                    MatchImplications::Track
                } else {
                    MatchImplications::Ignore
                },
            },
        };
        Term {
            expr: id.index(),
            kind,
        }
    }

    fn fields(
        &mut self,
        ctor: CtorId,
        types: &[TypeId],
        test: Test,
        elements: Option<&Elements>,
    ) -> Vec<FieldBinding> {
        types
            .iter()
            .enumerate()
            .map(|(at, &ty)| {
                let field = match test {
                    Test::Wrapper | Test::Empty => Field::Whole,
                    Test::Step(rest) if rest == at => Field::Rest,
                    _ => Field::Slot {
                        slot: super::ranges::slot(self.program, ctor, at),
                        tags: tag_count(self.program, ty),
                        within: elements.and_then(|elements| elements.fields[at]),
                    },
                };
                FieldBinding {
                    site: self.site(),
                    field,
                }
            })
            .collect()
    }

    fn elements_of(&self, binding: ExprId, kind: &Kind) -> Option<Rc<Elements>> {
        match (kind, self.program.expr(binding)) {
            (_, Expr::Static(value)) => {
                Elements::of(self.program, self.program.constant(value)).map(Rc::new)
            }
            (Kind::Copy(from), _) => self.elements[*from].clone(),
            (
                Kind::Call(Call {
                    recognition:
                        CallRecognition {
                            sequence: Some(SequenceOperation::Drop | SequenceOperation::Take),
                            ..
                        },
                    args,
                    ..
                }),
                _,
            ) => self.elements[*args.first()?].clone(),
            _ => None,
        }
    }

    fn constant(&self, value: super::ConstId) -> Kind {
        let constant = self.program.constant(value);
        let exact = match constant.view() {
            super::ConstantView::Natural(number) => u128::try_from(number.to_biguint()).ok(),
            _ => None,
        };
        let mut found = Constants {
            program: self.program,
            stores: Vec::new(),
            held: HashMap::default(),
            outside: Vec::new(),
        };
        found.fields(constant);
        let record = match constant.view() {
            super::ConstantView::Constructor(ctor) => {
                let fields = ctor.fields();
                Some(ConstructorBounds {
                    ctor: ctor.constructor().index(),
                    payload: Payload::constant(self.program, &fields),
                    fields: fields
                        .into_iter()
                        .map(|field| constant_bounds(self.program, field))
                        .collect(),
                })
            }
            _ => None,
        };
        Kind::Const {
            value: constant_bounds(self.program, constant),
            exact,
            record,
            stores: found.stores,
            resets: unknown(self.program, &found.outside),
        }
    }

    fn build(&self, ctor: CtorId, args: super::Range) -> Kind {
        let owner = self.program.ctor(ctor).owner;
        let built = if single_field(self.program, owner).is_some() {
            Built::Wrap
        } else {
            match shape(self.program, owner) {
                Shape::Spine { nil, .. } if ctor == nil => Built::Empty,
                Shape::Spine { recursive, .. }
                    if matches!(
                        super::type_shape(self.program, owner),
                        super::TypeShape::Sequence { .. }
                    ) =>
                {
                    Built::Push(recursive)
                }
                Shape::Spine { recursive, .. } => Built::Step(recursive),
                Shape::Tagged => Built::Tag(u64::from(self.program.tag(ctor))),
            }
        };
        Kind::Build {
            ctor: ctor.index(),
            args: self.atoms(args),
            slots: super::ranges::slot(self.program, ctor, 0),
            built,
        }
    }

    /// The constant may occur on either side of the test.
    fn test(&mut self, args: &[usize]) {
        let &[left, right] = args else { return };
        for (param, number) in [(left, right), (right, left)] {
            if param < self.params
                && let Some(number) = self.known[number]
                && let Ok(number) = u64::try_from(number)
            {
                self.tested.push(ParameterTest {
                    function: self.function,
                    parameter: param,
                    number,
                });
            }
        }
    }

    fn call(&mut self, called: FnId, args: super::Range) -> Kind {
        let args = self.atoms(args);
        let operation = self.recognised.operations[called.index()];
        if operation == Some(Operation::Mod)
            && let Some(Some(divisor)) = args.get(1).map(|&at| self.known[at])
            && divisor > 0
            && let Ok(below) = u64::try_from(divisor - 1)
        {
            self.divisors.push(below);
        }
        if matches!(operation, Some(Operation::Equals { .. })) {
            self.test(&args);
        }
        let function = self.program.function(called);
        Kind::Call(Call {
            callee: called.index(),
            args,
            recognition: CallRecognition {
                arithmetic: operation.map(|operation| ArithmeticRecognition {
                    operation,
                    tags: tags(self.program, operation),
                }),
                sequence: self.recognised.sequences[called.index()],
            },
            float: self.float_bounds(called),
            count: self.recognised.counts[called.index()],
            truncation: self.recognised.truncations[called.index()],
            exit: if self.program.ctors(function.result).is_empty() {
                CallExit::Diverges
            } else {
                CallExit::Returns
            },
        })
    }

    fn float_bounds(&self, called: FnId) -> Option<FloatBounds> {
        let function = self.program.function(called);
        function.float.and_then(|float| {
            let (wrappers, _) = super::floats::wrapped(self.program, function.result)?;
            let pattern = Bounds {
                low: 0,
                high: Some(float.format.greatest()),
            };
            let slots = wrappers
                .into_iter()
                .map(|wrapper| super::ranges::slot(self.program, wrapper, 0))
                .collect();
            Some(FloatBounds {
                operation: float,
                pattern,
                slots,
            })
        })
    }

    fn arm(&mut self, ctor: CtorId, body: Body, elements: Option<&Elements>) -> Arm {
        let elements = elements.filter(|elements| elements.cons == ctor);
        let owner = self.program.ctor(ctor).owner;
        let types = self.program.fields(ctor).to_vec();
        let test = if single_field(self.program, owner).is_some() {
            Test::Wrapper
        } else {
            match shape(self.program, owner) {
                Shape::Spine { nil, .. } if ctor == nil => Test::Empty,
                Shape::Spine { recursive, .. } => Test::Step(recursive),
                Shape::Tagged => Test::Tag(u64::from(self.program.tag(ctor))),
            }
        };
        let fields = self.fields(ctor, &types, test, elements);
        let level = self.known.len();
        self.known.resize(level + types.len(), None);
        self.elements.resize(level + types.len(), None);
        if let (Some(elements), Test::Step(rest)) = (elements, test) {
            self.elements[level + rest] = Some(Rc::new(elements.clone()));
        }
        let body = self.block(body);
        self.known.truncate(level);
        self.elements.truncate(level);
        Arm {
            ctor: ctor.index(),
            test,
            fields,
            body,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Elements {
    cons: CtorId,
    fields: Vec<Option<Bounds>>,
}

impl Elements {
    fn of(program: &Program, value: super::Constant<'_>) -> Option<Self> {
        let super::ConstantView::Spine(spine) = value.view() else {
            return None;
        };
        let Shape::Spine {
            cons, recursive, ..
        } = shape(program, value.owner())
        else {
            return None;
        };
        if spine.length() > ELEMENTS_READ.into() || spine.length() == 0u8.into() {
            return None;
        }
        let width = program.fields(cons).len();
        let mut fields: Vec<Option<Bounds>> = vec![Some(Bounds::NOTHING); width];
        fields[recursive] = None;
        if let Some(bytes) = spine.to_bytes() {
            let element = usize::from(recursive == 0);
            let (low, high) = (bytes.iter().min()?, bytes.iter().max()?);
            fields[element] = Some(Bounds {
                low: u64::from(*low),
                high: Some(u64::from(*high)),
            });
            return Some(Self { cons, fields });
        }
        for each in spine.elements() {
            for (at, field) in each.into_iter().enumerate() {
                let at = if at >= recursive { at + 1 } else { at };
                if let Some(stored) = &mut fields[at] {
                    *stored = stored.or(constant_bounds(program, field));
                }
            }
        }
        // An unconstrained field gives no information beyond the slot's bounds.
        for stored in &mut fields {
            if stored.is_some_and(|bounds| bounds.high.is_none()) {
                *stored = None;
            }
        }
        Some(Self { cons, fields })
    }
}

struct Constants<'a> {
    program: &'a Program,
    /// What the constant builds, but for each value that the ones before it
    /// in its slot already hold. A table's rows would otherwise be settled
    /// one by one at every walk.
    stores: Vec<SlotBounds>,
    held: HashMap<usize, Bounds>,
    outside: Vec<TypeId>,
}

impl Constants<'_> {
    fn store(&mut self, slot: usize, bounds: Bounds) {
        if let Some(held) = self.held.get_mut(&slot) {
            if bounds.within(*held) {
                return;
            }
            *held = held.or(bounds);
        } else {
            self.held.insert(slot, bounds);
        }
        self.stores.push(SlotBounds { slot, bounds });
    }

    fn fields(&mut self, value: super::Constant<'_>) {
        let super::ConstantView::Constructor(ctor) = value.view() else {
            if let super::ConstantView::Spine(spine) = value.view() {
                self.spine_fields(value.owner(), spine);
            }
            return;
        };
        for (at, field) in ctor.fields().into_iter().enumerate() {
            let place = super::ranges::slot(self.program, ctor.constructor(), at);
            self.store(place, constant_bounds(self.program, field));
            self.fields(field);
        }
    }

    /// Long non-byte spines contribute unknown field bounds.
    fn spine_fields(&mut self, owner: TypeId, spine: super::SpineView<'_>) {
        let Shape::Spine {
            cons, recursive, ..
        } = shape(self.program, owner)
        else {
            self.outside.push(owner);
            return;
        };
        let Some(bytes) = spine.to_bytes() else {
            if spine.length() > ELEMENTS_READ.into() {
                self.outside.push(owner);
            } else {
                self.spine_elements(spine, cons, recursive);
            }
            return;
        };
        let (Some(&low), Some(&high)) = (bytes.iter().min(), bytes.iter().max()) else {
            return;
        };
        let element = usize::from(recursive == 0);
        self.store(
            super::ranges::slot(self.program, cons, element),
            Bounds {
                low: u64::from(low),
                high: Some(u64::from(high)),
            },
        );
    }

    fn spine_elements(&mut self, spine: super::SpineView<'_>, cons: CtorId, recursive: usize) {
        for fields in spine.elements() {
            for (at, field) in fields.into_iter().enumerate() {
                let at = if at >= recursive { at + 1 } else { at };
                let slot = super::ranges::slot(self.program, cons, at);
                self.store(slot, constant_bounds(self.program, field));
                self.fields(field);
            }
        }
    }
}

pub(super) fn constant_bounds(program: &Program, value: super::Constant<'_>) -> Bounds {
    let value = super::single_field_constant(program, value);
    match value.view() {
        super::ConstantView::Natural(number) => number.try_u64().map_or(Bounds::ANY, Bounds::at),
        super::ConstantView::Constructor(ctor)
            if program
                .ctors(value.owner())
                .iter()
                .all(|c| program.types_of(c.fields).is_empty())
                || matches!(shape(program, value.owner()), Shape::Tagged) =>
        {
            Bounds::at(u64::from(program.tag(ctor.constructor())))
        }
        super::ConstantView::Spine(spine) => {
            u64::try_from(spine.length()).map_or(Bounds::ANY, Bounds::at)
        }
        super::ConstantView::Constructor(_) => Bounds::ANY,
    }
}

/// Tracking tag implications helps only when a later match can use them.
fn collect_tag_uses(
    program: &Program,
    body: Body,
    params: usize,
    operations: &[Option<Operation>],
) -> HashSet<ExprId> {
    let mut found = TagUses {
        program,
        operations,
        scope: vec![None; params],
        aliases: HashMap::default(),
        compared: HashMap::default(),
        pending: Vec::new(),
    };
    found.body(body);
    let mut tracks_implications = HashSet::default();
    while let Some(expr) = found.pending.pop() {
        if !tracks_implications.insert(expr) {
            continue;
        }
        match program.expr(expr) {
            Expr::Atom(_) => found.pending.extend(found.aliases.get(&expr)),
            Expr::Call(..) => {
                found
                    .pending
                    .extend(found.compared.get(&expr).into_iter().flatten());
            }
            Expr::Match(_, arms) => {
                found
                    .pending
                    .extend(program.arms(arms).iter().map(|arm| arm.body.tail));
            }
            _ => {}
        }
    }
    tracks_implications
}

struct TagUses<'a> {
    program: &'a Program,
    operations: &'a [Option<Operation>],
    scope: Vec<Option<ExprId>>,
    aliases: HashMap<ExprId, ExprId>,
    compared: HashMap<ExprId, Vec<ExprId>>,
    pending: Vec<ExprId>,
}

impl TagUses<'_> {
    fn call(&mut self, id: ExprId, callee: FnId, args: super::model::Range) {
        if matches!(
            self.operations.get(callee.index()).copied().flatten(),
            Some(Operation::LessThan { .. } | Operation::Equals { .. })
        ) {
            let bindings = self
                .program
                .atoms(args)
                .iter()
                .filter_map(|atom| self.scope[atom.0.index()])
                .collect();
            self.compared.insert(id, bindings);
        }
    }

    fn body(&mut self, body: Body) {
        let level = self.scope.len();
        for &binding in self.program.bindings(body.bindings) {
            self.expr(binding);
            self.scope.push(Some(binding));
        }
        self.expr(body.tail);
        self.scope.truncate(level);
    }

    fn expr(&mut self, id: ExprId) {
        match self.program.expr(id) {
            Expr::Atom(atom) => {
                if let Some(binding) = self.scope[atom.0.index()] {
                    self.aliases.insert(id, binding);
                }
            }
            Expr::Call(callee, args) => self.call(id, callee, args),
            Expr::Match(scrutinee, arms) => {
                let arms = self.program.arms(arms);
                if let Some(arm) = arms.first() {
                    let owner = self.program.ctor(arm.ctor).owner;
                    if single_field(self.program, owner).is_none()
                        && matches!(shape(self.program, owner), Shape::Tagged)
                        && let Some(binding) = self.scope[scrutinee.0.index()]
                    {
                        self.pending.push(binding);
                    }
                }
                for arm in arms {
                    let level = self.scope.len();
                    self.scope
                        .resize(level + self.program.fields(arm.ctor).len(), None);
                    self.body(arm.body);
                    self.scope.truncate(level);
                }
            }
            _ => {}
        }
    }
}
