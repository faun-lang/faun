//! Checked HIR: types and elaboration decisions belong to their occurrences.
//!
//! Calls through generic bounds and generic numerals remain explicit until
//! specialization. No source syntax or site-indexed inference tables are needed
//! to interpret an expression. Patterns cannot contain an ambiguous constructor.

use crate::literal::{Notation, Sign};
use rustc_hash::FxHashMap as HashMap;
use serde::{Deserialize, Serialize};

use crate::ast::Span;
use crate::blessed::LiteralExpr;
use crate::check::{InferredBound, InferredScheme, Ty};
use crate::hir::{self as h, LocalId, SiteId};
use crate::{ModuleId, Symbol};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Program {
    pub functions: Vec<Function>,
    #[serde(serialize_with = "crate::sorted::map")]
    pub data: HashMap<Symbol, crate::declarations::Data>,
    #[serde(serialize_with = "crate::sorted::map")]
    pub members: HashMap<(Symbol, Symbol), Symbol>,
    /// Each numeral written at a type whose `from_nat` says whether it
    /// takes the number: asked once every definition is checked, of all a
    /// package writes, whether or not anything reaches the numeral.
    pub narrowed: Vec<Written>,
}

/// A numeral at the type named, and where it is written.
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
    pub definition: Definition,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Definition {
    External(Symbol),
    Body(Vec<Clause>),
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Clause {
    pub span: Span,
    pub signature: Signature,
    pub bounds: Vec<InferredBound>,
    pub patterns: Vec<Pattern>,
    /// Where each parameter's pattern is written; empty for a clause the
    /// compiler writes.
    pub pattern_spans: Vec<Span>,
    pub guard: Option<Expr>,
    pub body: Body,
    pub locals: u32,
    /// Its parameters named with `!`, which it calls as effects.
    pub effects: Vec<crate::hir::EffectParameter>,
}

impl Clause {
    /// Its guard, then its body's expressions.
    pub(crate) fn exprs(&self) -> impl Iterator<Item = &Expr> {
        self.guard.iter().chain(self.body.exprs())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Signature {
    pub parameters: Vec<Ty>,
    pub result: Ty,
}

pub type Pattern = h::Pattern<Decided>;

/// What a typed pattern holds of a word a declaration claims: nothing,
/// since checking decides each.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Decided {}

/// One arm; see [`crate::hir::Arm`].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Arm {
    pub pattern: Pattern,
    pub guard: Option<Expr>,
    pub body: Expr,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Body {
    pub bindings: Vec<Binding>,
    pub result: Expr,
}

impl Body {
    /// Each line's value, then the answer.
    pub(crate) fn exprs(&self) -> impl Iterator<Item = &Expr> {
        let values = self.bindings.iter().map(|binding| &binding.value);
        values.chain([&self.result])
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Binding {
    pub pattern: Pattern,
    pub value: Expr,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Expr {
    pub site: SiteId,
    pub span: Span,
    pub ty: Ty,
    pub kind: ExprKind,
}

impl Expr {
    /// Visit each expression directly inside this one, in the order it is
    /// worked out. A walk matches the forms it has something to say of and
    /// leaves the rest to this.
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
            ExprKind::Spliced(_, value) => visit(value),
            ExprKind::Lambda(_, inner)
            | ExprKind::Is(inner, _)
            | ExprKind::Project(inner, _)
            | ExprKind::Widen(inner)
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

    /// Visit this expression, then every one inside it.
    pub(crate) fn for_each_within<'a>(&'a self, visit: &mut impl FnMut(&'a Self)) {
        visit(self);
        self.for_each_child(|child| child.for_each_within(visit));
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Target {
    Direct(Symbol),
    /// Through a `where` bound, met at each specialization by `owner`'s
    /// member. A `bare` one, named with no call, is `owner`'s field where it
    /// has one.
    Bound {
        owner: Ty,
        member: Symbol,
        bare: bool,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Numeral {
    pub magnitude: num_bigint::BigUint,
    pub sign: Sign,
    pub scale: Option<u32>,
    /// Whether it was written as a character literal.
    pub notation: Notation,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ExprKind {
    Local(LocalId),
    Function(Symbol),
    Constructor(Symbol),
    Construct(Symbol, Vec<Expr>),
    Literal(LiteralExpr),
    Numeral(Numeral),
    Record(Vec<(Symbol, Expr)>),
    Update(Box<Expr>, Vec<(Symbol, Expr)>),
    Tuple(Vec<Expr>),
    Lambda(Vec<Pattern>, Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    /// Arguments include the receiver, when there is one.
    Method(Target, Vec<Expr>),
    /// `left & right` or `left | right`: a call of the target, which at
    /// `Bool` is the connective, the right worked out only where the left
    /// has not decided. Which it is is known once the target is, where the
    /// call is specialized.
    Connective(Target, Box<Expr>, Box<Expr>),
    /// `${value}`: the value itself where it is a `Str`, and its `to_str`
    /// through the target otherwise. Which it is is known where the splice
    /// is specialized, as a connective's is.
    Spliced(Target, Box<Expr>),
    Project(Box<Expr>, Symbol),
    Widen(Box<Expr>),
    Try(Box<Expr>),
    /// `return value`; see [`crate::hir::ExprKind::Return`].
    Return(Box<Expr>),
    /// `if condition then yes else no`; see [`crate::hir::ExprKind::If`].
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `value is pattern`; see [`crate::hir::ExprKind::Is`].
    Is(Box<Expr>, Pattern),
    /// `value is ( arms )`; see [`crate::hir::ExprKind::Match`].
    Match(Box<Expr>, Vec<Arm>),
    /// Bindings, then the answer; see [`crate::hir::ExprKind::Block`].
    Block(Box<Body>),
}
