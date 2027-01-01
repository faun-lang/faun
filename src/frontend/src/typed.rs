//! The program after checking. Each expression has its type and what the
//! checker decided about it, such as the method that a call uses.
//!
//! Generic bounds and numerals of generic types stay until specialization.

use crate::literal::{Notation, Sign};
use num_bigint::BigUint;
use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cell::OnceCell;
use std::ops::{Deref, DerefMut};

use crate::ast::Span;
use crate::blessed::LiteralExpr;
use crate::check::{InferredBound, InferredScheme, Ty};
use crate::diagnostic::ModuleSite;
use crate::hir::{self as h, LocalId, SiteId};
use crate::{ModuleId, Symbol};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Program {
    pub functions: Vec<Function>,
    #[serde(serialize_with = "crate::sorted::map")]
    pub data: HashMap<Symbol, crate::declarations::Data>,
    #[serde(serialize_with = "crate::sorted::map")]
    pub members: HashMap<(Symbol, Symbol), Symbol>,
    /// The numerals that are converted at compile time. Each conversion is
    /// checked, even if no call can reach the numeral.
    pub narrowed: Vec<Written>,
    /// The arithmetic written between plain numbers.
    #[serde(serialize_with = "crate::sorted::map")]
    pub arithmetic: HashMap<SiteId, Arithmetic>,
    /// The top-level values that are plain numbers.
    #[serde(serialize_with = "crate::sorted::map")]
    pub plain_values: HashMap<Symbol, Plain>,
    /// The use elsewhere that decided the type of a top-level value.
    #[serde(serialize_with = "crate::sorted::map")]
    pub(crate) deciding_uses: HashMap<Symbol, ModuleSite>,
}

/// A number that is the same however the program runs. A name bound to such a
/// number counts as the number itself.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Plain {
    Numeral(BigUint),
    /// The arithmetic at this site.
    Arithmetic(SiteId),
    /// A top-level value. It may turn out not to be a plain number.
    Value(Symbol),
}

/// An operator between plain numbers. It is an error if the type can't hold the
/// exact result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Arithmetic {
    pub operator: ArithmeticOperator,
    pub sides: [Plain; 2],
    pub at: ModuleSite,
    /// The type of the result. It is `None` in a generic definition, whose uses
    /// decide the type.
    pub ty: Option<Ty>,
    /// The top-level value it is written in.
    pub value: Option<Symbol>,
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub enum ArithmeticOperator {
    Add,
    Subtract,
    Multiply,
    ShiftLeft,
}

impl Program {
    /// Each function with a body that the target says something of, by name.
    pub(crate) fn marked(&self) -> HashMap<Symbol, h::Marks> {
        let bodies = self.functions.iter();
        let bodies = bodies.filter(|each| matches!(each.definition, Definition::Body(_)));
        bodies
            .map(|each| (each.name, each.marks()))
            .filter(|(_, marks)| *marks != h::Marks::default())
            .collect()
    }

    pub(crate) fn extend(&mut self, next: Self) {
        self.functions.extend(next.functions);
        self.data.extend(next.data);
        self.members.extend(next.members);
        self.narrowed.extend(next.narrowed);
        self.arithmetic.extend(next.arithmetic);
        self.plain_values.extend(next.plain_values);
        self.deciding_uses.extend(next.deciding_uses);
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Written {
    pub module: ModuleId,
    pub span: Span,
    pub ty: Symbol,
    pub numeral: LiteralExpr,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Function {
    pub module: ModuleId,
    pub span: Span,
    pub name: Symbol,
    pub scheme: InferredScheme,
    /// `None` if the compiler generated the definition or inferred its type.
    pub signature: Option<WrittenSignature>,
    pub definition: Definition,
}

/// Where a definition's signature is.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WrittenSignature {
    pub span: Span,
    /// Where each parameter's type is written. Empty if an alias stands for the
    /// whole function type.
    pub parameters: Vec<Span>,
    pub marks: h::Marks,
}

impl WrittenSignature {
    pub(crate) fn of(signature: &h::SignatureDecl) -> Option<Self> {
        let h::SignatureSource::Written { parameters, .. } = &signature.source else {
            return None;
        };
        Some(Self {
            span: signature.span,
            parameters: parameters.clone(),
            marks: signature.marks,
        })
    }
}

impl Function {
    /// What a target says of the function after its type.
    pub(crate) fn marks(&self) -> h::Marks {
        match (&self.definition, &self.signature) {
            (Definition::External(routine), _) => routine.marks,
            (Definition::Body(_), Some(signature)) => signature.marks,
            (Definition::Body(_), None) => h::Marks::default(),
        }
    }

    pub(crate) fn clauses(&self) -> &[Clause] {
        match &self.definition {
            Definition::Body(clauses) => clauses,
            Definition::External(_) => &[],
        }
    }

    pub(crate) const fn site(&self) -> ModuleSite {
        ModuleSite::new(self.module, self.span)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Definition {
    External(crate::hir::Routine),
    Body(Clauses),
}

/// The clauses of a function, which a snapshot stores as separate bytes for
/// each function. They are decoded when they are first needed, because a
/// program calls few of a library's functions.
#[derive(Clone)]
pub struct Clauses {
    /// The encoded clauses. Empty if the clauses didn't come from a snapshot or
    /// may have been changed since.
    written: Box<[u8]>,
    read: OnceCell<Vec<Clause>>,
}

impl Clauses {
    pub(crate) fn are_read(&self) -> bool {
        self.read.get().is_some()
    }

    fn read(&self) -> &Vec<Clause> {
        self.read.get_or_init(|| {
            Ty::in_snapshot(|| postcard::from_bytes(&self.written))
                .expect("the compiler that wrote a snapshot reads its clauses")
        })
    }
}

impl From<Vec<Clause>> for Clauses {
    fn from(clauses: Vec<Clause>) -> Self {
        Self {
            written: Box::default(),
            read: OnceCell::from(clauses),
        }
    }
}

impl Deref for Clauses {
    type Target = [Clause];

    fn deref(&self) -> &[Clause] {
        self.read()
    }
}

impl DerefMut for Clauses {
    fn deref_mut(&mut self) -> &mut [Clause] {
        self.read();
        self.written = Box::default();
        self.read.get_mut().expect("the clauses were just read")
    }
}

impl<'a> IntoIterator for &'a Clauses {
    type Item = &'a Clause;
    type IntoIter = std::slice::Iter<'a, Clause>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl std::fmt::Debug for Clauses {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.read().fmt(f)
    }
}

impl Serialize for Clauses {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if !self.written.is_empty() {
            return serializer.serialize_bytes(&self.written);
        }
        let written = Ty::in_snapshot(|| postcard::to_allocvec(self.read()))
            .map_err(serde::ser::Error::custom)?;
        serializer.serialize_bytes(&written)
    }
}

impl<'de> Deserialize<'de> for Clauses {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Self {
            written: <&[u8]>::deserialize(deserializer)?.into(),
            read: OnceCell::new(),
        })
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Clause {
    pub span: Span,
    pub signature: Signature,
    pub bounds: Vec<InferredBound>,
    pub patterns: Vec<Pattern>,
    /// Empty for a clause that the compiler generated.
    pub pattern_spans: Vec<Span>,
    pub guard: Option<Expr>,
    pub body: Body,
    pub locals: u32,
    /// The parameters whose names end in `!`. The clause can call them as
    /// effects.
    pub effects: Vec<crate::hir::EffectParameter>,
}

impl Clause {
    /// Visit bindings of this clause and its nested blocks, including guards.
    pub(crate) fn for_each_binding<'a>(&'a self, mut visit: impl FnMut(&'a Binding)) {
        self.body.bindings.iter().for_each(&mut visit);
        for expression in self.exprs() {
            expression.for_each_within(&mut |inner| {
                if let ExprKind::Block(body) = &inner.kind {
                    body.bindings.iter().for_each(&mut visit);
                }
            });
        }
    }

    /// Returns the guard and then the body's expressions. Public for tools.
    pub fn exprs(&self) -> impl Iterator<Item = &Expr> {
        self.guard.iter().chain(self.body.exprs())
    }

    /// Whether it is in the source. The compiler writes a derived member's.
    pub(crate) const fn is_written(&self) -> bool {
        self.pattern_spans.len() == self.patterns.len()
    }

    pub(crate) const fn parameters_span(&self) -> Span {
        match self.pattern_spans.as_slice() {
            [first, .., last] => first.through(*last),
            [only] => *only,
            [] => self.span,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Signature {
    pub parameters: Vec<Ty>,
    pub result: Ty,
}

pub type Pattern = h::Pattern;

/// See [`crate::hir::Arm`].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Arm {
    pub pattern: Pattern,
    pub pattern_span: Span,
    pub guard: Option<Expr>,
    pub body: Expr,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Body {
    pub bindings: Vec<Binding>,
    pub result: Expr,
}

impl Body {
    pub(crate) fn exprs(&self) -> impl Iterator<Item = &Expr> {
        let values = self.bindings.iter().map(|binding| &binding.value);
        values.chain([&self.result])
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Binding {
    pub pattern: Pattern,
    pub pattern_span: Span,
    pub value: Expr,
}

impl Binding {
    /// Returns whether the line is only a value, with no pattern written.
    ///
    /// A field in a builder or an update also has its pattern in the same place
    /// as its value, but that pattern is a name.
    pub(crate) fn is_bare(&self) -> bool {
        self.pattern_span == self.value.span && !matches!(self.pattern, Pattern::Bind(_))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Expr {
    pub site: SiteId,
    pub span: Span,
    pub ty: Ty,
    pub kind: ExprKind,
}

impl Expr {
    /// Visits the direct children in evaluation order.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm per expression form, so a new form must say what is inside it"
    )]
    pub(crate) fn for_each_child<'a>(&'a self, mut visit: impl FnMut(&'a Self)) {
        match &self.kind {
            ExprKind::Local(_)
            | ExprKind::Function(_)
            | ExprKind::Constructor(_)
            | ExprKind::Literal(_)
            | ExprKind::Numeral(_) => {}
            ExprKind::Construct(_, list) | ExprKind::Tuple(list) | ExprKind::Method(_, list) => {
                list.iter().for_each(visit);
            }
            ExprKind::List(elements, rest) => {
                elements.iter().chain(rest.as_deref()).for_each(visit);
            }
            ExprKind::Record(fields) => {
                for (_, value) in fields {
                    visit(value);
                }
            }
            ExprKind::Update(base, fields) => {
                visit(base);
                for (_, value) in fields {
                    visit(value);
                }
            }
            ExprKind::Call(head, arguments) => {
                visit(head);
                arguments.iter().for_each(visit);
            }
            ExprKind::Connective(_, left, right) => {
                visit(left);
                visit(right);
            }
            ExprKind::Interpolated { value: inner, .. }
            | ExprKind::Lambda(_, inner)
            | ExprKind::Is(inner, _)
            | ExprKind::Project(inner, _)
            | ExprKind::Try(inner)
            | ExprKind::Return(inner) => visit(inner),
            ExprKind::If(condition, yes, no) => {
                visit(condition);
                visit(yes);
                visit(no);
            }
            ExprKind::Match(value, arms) => {
                visit(value);
                for arm in arms {
                    arm.guard.iter().chain([&arm.body]).for_each(&mut visit);
                }
            }
            ExprKind::Block(body) => body.exprs().for_each(visit),
        }
    }

    /// Visits this expression, then those within it. Public for tools.
    pub fn for_each_within<'a>(&'a self, visit: &mut impl FnMut(&'a Self)) {
        visit(self);
        self.for_each_child(|child| child.for_each_within(visit));
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Target {
    Direct(Symbol),
    /// A member that a bound requires. Specialization finds its implementation.
    /// A `bare` member is read without a call, so it can also be a field.
    Bound {
        owner: Ty,
        member: Symbol,
        bare: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Numeral {
    pub magnitude: BigUint,
    pub sign: Sign,
    pub scale: Option<u32>,
    pub notation: Notation,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ExprKind {
    Local(LocalId),
    Function(Symbol),
    Constructor(Symbol),
    Construct(Symbol, Vec<Expr>),
    /// The elements of a list literal, and the list they are put in front of.
    /// Without one, the list ends there.
    ///
    /// The literal is a single node so that no pass recurses once for each
    /// element, as it would for nested `Cons`.
    List(Vec<Expr>, Option<Box<Expr>>),
    Literal(LiteralExpr),
    Numeral(Numeral),
    Record(Vec<(Symbol, Expr)>),
    Update(Box<Expr>, Vec<(Symbol, Expr)>),
    Tuple(Vec<Expr>),
    Lambda(Vec<Pattern>, Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    /// The first argument is the receiver, if there is one.
    Method(Target, Vec<Expr>),
    /// An `&` or `|`. Specialization makes it short-circuit if the target is a
    /// method of `Bool`.
    Connective(Target, Box<Expr>, Box<Expr>),
    /// Specialization uses the value as it is if it's a `Str`, and calls
    /// `inspect` on any other value.
    Interpolated {
        target: Target,
        value: Box<Expr>,
        /// The string that this is a part of.
        string: Span,
    },
    Project(Box<Expr>, Symbol),
    Try(Box<Expr>),
    /// See [`crate::hir::ExprKind::Return`].
    Return(Box<Expr>),
    /// See [`crate::hir::ExprKind::If`].
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// See [`crate::hir::ExprKind::Is`].
    Is(Box<Expr>, Pattern),
    /// See [`crate::hir::ExprKind::Match`].
    Match(Box<Expr>, Vec<Arm>),
    /// See [`crate::hir::ExprKind::Block`].
    Block(Box<Body>),
}
