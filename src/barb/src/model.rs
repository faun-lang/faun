//! Terms, declarations, and their IDs.
//!
//! [`super::Program`] owns the pools these values refer to.

pub use crate::index::Range;
use crate::index::index;

// `Symbol` is a name. Most IR passes do not read the characters of one: names are
// compared, hashed and copied as integers, and the string is read back only
// to render it. The table belongs to the program, like every other pool
// here, so a program is a self-contained value and two of them cannot
// disagree about what a symbol means.
//
// Each ID is passed out by the program that holds what it names, and read
// back by position only to key a side table: what a program has is walked
// through it, as `Program::function_ids` walks its functions, and no tier
// below makes an ID from a position. The tests of those tiers do, to name
// what a fixture built, so `test-support` makes one public for them.
#[cfg(not(feature = "test-support"))]
index!(pub ExprId, FnId, TypeId, CtorId, ConstId, Local, Symbol; at pub(crate));
#[cfg(feature = "test-support")]
index!(pub ExprId, FnId, TypeId, CtorId, ConstId, Local, Symbol; at pub);

impl Local {
    /// The local bound `count` places after this one.
    pub(super) fn offset(self, count: usize) -> Self {
        Self::at(self.index() + count)
    }

    /// The number of places after `base`, or `None` if this comes before it.
    pub(super) fn since(self, base: Self) -> Option<usize> {
        self.index().checked_sub(base.index())
    }
}

/// An argument: a local, and nothing else. That is what A-normal form buys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Atom(pub Local);

impl Atom {
    /// Refer to the local bound at this level.
    pub(super) fn at(level: usize) -> Self {
        Self(Local::at(level))
    }
}

/// A term.
///
/// Binders are implicit. Locals are de Bruijn levels: a function's parameters
/// are the first of them, each [`Body`] binding binds the next, and an [`Arm`] binds
/// its constructor's fields in order. Two sibling arms reuse the same levels
/// because they are alternative paths, so a term carries no names and two
/// structurally equal terms are equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expr {
    /// A bare atom.
    Atom(Atom),
    /// A saturated constructor application.
    Con(CtorId, Range),
    /// A value known outright, held encoded rather than as a chain of `Con`.
    Static(ConstId),
    /// A saturated call to a top-level name. Every recursive edge is one.
    Call(FnId, Range),
    /// Destructuring. An arm per constructor of the scrutinee's type.
    Match(Atom, Range),
}

impl Expr {
    pub(crate) const fn call(self) -> Option<(FnId, Range)> {
        match self {
            Self::Call(callee, args) => Some((callee, args)),
            _ => None,
        }
    }

    pub(crate) const fn matched(self) -> Option<(Atom, Range)> {
        match self {
            Self::Match(on, arms) => Some((on, arms)),
            _ => None,
        }
    }

    pub(crate) const fn construction(self) -> Option<(CtorId, Range)> {
        match self {
            Self::Con(ctor, fields) => Some((ctor, fields)),
            _ => None,
        }
    }

    pub(crate) const fn constant(self) -> Option<ConstId> {
        match self {
            Self::Static(id) => Some(id),
            _ => None,
        }
    }

    pub(crate) const fn atom(self) -> Option<Atom> {
        match self {
            Self::Atom(atom) => Some(atom),
            _ => None,
        }
    }
}

/// A run of bindings and the expression they are for. Each binding takes the
/// next local, in order, and the tail answers the body's value.
///
/// This is the shape of a region of machine IR one tier down, so that lowering
/// a body is a scan rather than a change of shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Body {
    pub bindings: Range,
    pub tail: ExprId,
}

/// One branch of a match. Binds its constructor's fields as the next locals.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arm {
    pub ctor: CtorId,
    pub body: Body,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Type {
    pub name: Symbol,
    /// Whether diagnostic rendering writes this type at each use rather than
    /// as a separate declaration.
    pub(super) display: TypeDisplay,
    /// Whether a type shaped as a sequence is stored as a chain of cells:
    /// see `chains`.
    pub(super) chained: bool,
    pub(super) definition: TypeDefinition,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TypeDisplay {
    Inline,
    Declaration,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TypeDefinition {
    Declared,
    Defined {
        constructors: Range,
        shape: crate::TypeShape,
    },
}

impl Type {
    /// Return whether diagnostic rendering omits a separate declaration.
    #[must_use]
    pub const fn is_inline(&self) -> bool {
        matches!(self.display, TypeDisplay::Inline)
    }

    /// Whether the type is shaped as a sequence and stored as a chain of
    /// cells, since the program extends values of it that are still in use.
    #[must_use]
    pub const fn is_chained(&self) -> bool {
        self.chained
    }

    /// Constructors are assigned once, including an empty run for an empty type.
    ///
    /// # Panics
    /// If the declaration has not yet been defined.
    #[must_use]
    pub fn constructors(&self) -> Range {
        match self.definition {
            TypeDefinition::Defined { constructors, .. } => constructors,
            TypeDefinition::Declared => panic!("a type must be defined before use"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ctor {
    pub name: Symbol,
    pub owner: TypeId,
    /// The types of its fields, in order.
    pub fields: Range,
    /// Each field's name and declared bounds, parallel to `fields`.
    pub details: Range,
}

/// What a constructor's field is called, as its declaration said.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FieldDetail {
    pub name: Option<Symbol>,
}

/// One field of a constructor, as a type definition gives it: its type, and
/// optionally the name it is read by. A name is for reading: a program
/// printed, and a tier below naming what it holds.
#[derive(Clone, Copy, Debug)]
pub struct Field<'a> {
    pub ty: TypeId,
    pub name: Option<&'a str>,
}

impl<'a> Field<'a> {
    /// A field of type `ty`, unnamed.
    #[must_use]
    pub const fn of(ty: TypeId) -> Self {
        Self { ty, name: None }
    }

    #[must_use]
    pub const fn named(self, name: &'a str) -> Self {
        Self {
            name: Some(name),
            ..self
        }
    }
}

/// A body or a host declaration, never both.
///
/// A call of an external whose name
/// ends in `!` is observable: optimization may not discard, duplicate or
/// reorder it. Any other is pure. Defined functions may themselves call
/// external routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Definition {
    Body(Body),
    External {
        /// Provider name, which may differ from the source name.
        symbol: Symbol,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Parameter {
    pub name: Symbol,
}

/// The declaration a surviving specialized copy came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Variant {
    pub original: Symbol,
    pub reason: VariantReason,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VariantReason {
    NumericLayout,
    Constants(std::rc::Rc<[(usize, ConstId)]>),
    Generated,
}

impl VariantReason {
    #[must_use]
    pub fn describe(&self, program: &super::Program) -> String {
        match self {
            Self::NumericLayout => "numeric layout".to_owned(),
            Self::Generated => "generated entry or loop".to_owned(),
            Self::Constants(known) => {
                let bindings = known
                    .iter()
                    .map(|&(at, value)| {
                        format!("parameter {} = {}", at + 1, variant_value(program, value))
                    })
                    .collect::<Vec<_>>();
                bindings.join(", ")
            }
        }
    }
}

fn variant_value(program: &super::Program, value: ConstId) -> String {
    let known = program.constant(value);
    match known.view() {
        super::ConstantView::Constructor(constructor) => {
            let ctor = constructor.constructor();
            let name = program.name(program.ctor(ctor).name);
            if program.fields(ctor).is_empty() {
                name.to_owned()
            } else {
                format!("{name} (constant {})", value.index())
            }
        }
        super::ConstantView::Spine(_) if known.encoded().len() > 80 => {
            format!(
                "constant {} ({} encoded bytes)",
                value.index(),
                known.encoded().len()
            )
        }
        _ => program.render_known(value),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    /// Diagnostic name; frontend declarations preserve the source spelling.
    /// External linkage uses the symbol in `definition`, not this name.
    pub name: Symbol,
    /// The types of its parameters, which are the first locals.
    pub params: Range,
    /// Parameter names, parallel to `params`.
    pub(super) parameters: Range,
    pub result: TypeId,
    pub definition: Definition,
    /// The constructor of a task's step that a call of it is in a task. What its body says
    /// is for calls outside every task.
    pub(super) request: Option<Symbol>,
    /// Whether the standard package or the target's defines it.
    pub(super) in_library: bool,
    pub variant: Option<std::rc::Rc<Variant>>,
    /// The IEEE 754 operation its body computes, where its code is the
    /// standard's routine for one: see `floats::recognise`.
    pub(super) float: Option<crate::float::Float>,
    /// The format whose patterns it truncates to a magnitude, where its
    /// code is the standard's routine for that: see `floats::recognise`.
    pub(super) truncation: Option<crate::float::Format>,
    /// The definition of the source it is, or is a copy of.
    pub(super) written: super::program::Derived<Option<Origin>>,
}

/// What of the source a function came from.
#[derive(Clone, Debug)]
pub(super) struct Origin {
    pub place: super::places::PlaceId,
    /// Which parameter of the definition each parameter was at first, by
    /// the number in its name.
    pub parameters: std::rc::Rc<[Option<usize>]>,
}

impl Function {
    #[must_use]
    pub const fn body(&self) -> Option<Body> {
        match self.definition {
            Definition::Body(body) => Some(body),
            Definition::External { .. } => None,
        }
    }

    /// The name something outside answers a bodyless declaration by.
    #[must_use]
    pub const fn provider(&self) -> Option<Symbol> {
        match self.definition {
            Definition::External { symbol, .. } => Some(symbol),
            Definition::Body(_) => None,
        }
    }

    pub(super) const fn define(&mut self, body: Body) {
        self.definition = Definition::Body(body);
    }
}
