//! The members a closed record, a tuple or a tag row has without anything
//! declaring them: `equals`, `compare`, `inspect` and `hash_into`, each made at
//! the type specialization reached it at, from its components' own members.
//!
//! A declared type's members are written before checking instead, so they
//! are held to the signature and bounds written for them; see
//! [`crate::derive`]. Nothing is written for these, and what their
//! components are is known only here.

use super::{
    Body, Clause, Connective, Definition, Expr, ExprKind, Function, FunctionKey, Pattern,
    Specializer, Type, TypeKind, defect,
};
use crate::Symbol;
use crate::ast::Arrow;
use crate::check::Ty;
use crate::diagnostic::{Defect, LocateDefect, ModuleSite, PassError};
use crate::hir as h;

/// One way a value of a structural type is built: a tag of a row, a tuple,
/// or a record, and the types of its components in the order it is taken
/// apart in, a record's fields in the order of their names, as its type
/// keeps them: so a record is compared, hashed and shown field by field in
/// that order, whatever order it was written in.
struct Shape {
    kind: Kind,
    components: Vec<Type>,
}

enum Kind {
    Tag(Symbol),
    Tuple,
    /// Each component's field name.
    Record(Vec<Symbol>),
}

impl Shape {
    /// The ways a value of `ty` is built: one for each tag of a row.
    fn of(ty: Type) -> Vec<Self> {
        match ty.kind() {
            TypeKind::Variants(tags) => tags
                .iter()
                .map(|(label, fields)| Self {
                    kind: Kind::Tag(*label),
                    components: fields.clone(),
                })
                .collect(),
            TypeKind::Tuple(members) => vec![Self {
                kind: Kind::Tuple,
                components: members.clone(),
            }],
            TypeKind::Record(fields) => vec![Self {
                kind: Kind::Record(fields.iter().map(|(name, _)| *name).collect()),
                components: fields.iter().map(|(_, ty)| *ty).collect(),
            }],
            _ => unreachable!("only records, tuples and rows have structural members"),
        }
    }

    /// The pattern taking it apart, its components bound to the locals
    /// from `first` on.
    fn pattern(&self, first: u32) -> Pattern {
        let count = u32::try_from(self.components.len()).expect("fewer than 2^32 components");
        let binds = (first..first + count)
            .map(|index| Pattern::Bind(h::LocalId(index)))
            .collect();
        match &self.kind {
            Kind::Tag(label) => Pattern::Constructor(*label, binds),
            Kind::Tuple => Pattern::Product(binds),
            Kind::Record(names) => Pattern::Record(names.iter().copied().zip(binds).collect()),
        }
    }
}

impl Specializer<'_> {
    /// Whether `name` on these parameters is a closed record's or a
    /// tuple's own `equals`, `compare`, `inspect` or `hash_into`, or a tag row's
    /// own `equals` or `inspect`.
    pub(super) fn is_structural(&self, name: Symbol, parameters: &[Type]) -> bool {
        match parameters.first().map(|ty| ty.kind()) {
            Some(TypeKind::Record(_) | TypeKind::Tuple(_)) => self.is_product_member(name),
            Some(TypeKind::Variants(_)) => self.is_row_member(name),
            _ => false,
        }
    }

    pub(super) fn is_product_member(&self, name: Symbol) -> bool {
        self.is_row_member(name)
            || [self.prelude.compare, self.prelude.hash_into].contains(&Some(name))
    }

    pub(super) fn is_row_member(&self, name: Symbol) -> bool {
        [self.prelude.equals, self.prelude.inspect].contains(&Some(name))
    }

    /// Only `hash_into` has a type its owner does not give, its hasher's.
    pub(super) fn structural_type(&self, member: Symbol, owner: Ty, hasher: Ty) -> Ty {
        let named = |name| Ty::named(name, Vec::new());
        let member = Some(member);
        if member == self.prelude.inspect {
            Ty::function(vec![owner], Arrow::Pure, named(self.prelude.str_))
        } else if member == self.prelude.hash_into {
            Ty::function(vec![owner, hasher], Arrow::Pure, hasher)
        } else if member == self.prelude.compare {
            Ty::function(vec![owner, owner], Arrow::Pure, named(self.prelude.order))
        } else {
            Ty::function(vec![owner, owner], Arrow::Pure, named(self.prelude.bool_))
        }
    }

    /// The structural member `key` names, first asked for at `at`.
    pub(super) fn structural_function(
        &mut self,
        key: &FunctionKey,
        at: ModuleSite,
    ) -> Result<Function, PassError> {
        let member = Some(key.name);
        let receiver = &key.signature.parameters[0];
        let result_type = key.signature.result;
        let shapes = Shape::of(*receiver);
        let mut clauses = Vec::with_capacity(shapes.len() + 1);
        if member == self.prelude.inspect {
            for shape in &shapes {
                clauses.push(self.shown(key.name, at, shape)?);
            }
        } else if member == self.prelude.hash_into {
            for shape in &shapes {
                clauses.push(self.fed(key.name, at, result_type, shape)?);
            }
        } else {
            for shape in &shapes {
                clauses.push(self.componentwise(key.name, at, result_type, shape)?);
            }
            // Two different tags, where there are two to differ.
            if matches!(receiver.kind(), TypeKind::Variants(tags) if tags.len() != 1) {
                let unequal = expr(
                    at,
                    result_type,
                    ExprKind::Construct(self.prelude.bool_false, Vec::new()),
                );
                clauses.push(clause(vec![Pattern::Wild, Pattern::Wild], unequal));
            }
        }
        Ok(Function {
            captured: 0,
            key: key.clone(),
            site: at,
            definition: Definition::Body(clauses),
        })
    }

    /// `inspect` of one shape, as Ori writes it: a tag's name, its fields'
    /// own text after it in parentheses, `Invalid(3)`; a tuple's members in
    /// parentheses, `(1, "a")`; a record's fields after their names in
    /// braces, in the order of their names, `{x: 1, y: 2}`.
    fn shown(
        &mut self,
        member: Symbol,
        at: ModuleSite,
        shape: &Shape,
    ) -> Result<Clause, PassError> {
        let (open, close, empty) = match &shape.kind {
            Kind::Tag(label) => {
                let name = self.symbols.text(*label);
                (format!("{name}("), ")", name.to_owned())
            }
            Kind::Tuple => ("(".to_owned(), ")", "()".to_owned()),
            Kind::Record(_) => ("{".to_owned(), "}", "{}".to_owned()),
        };
        let names = match &shape.kind {
            Kind::Record(names) => names.iter().map(Some).collect(),
            Kind::Tag(_) | Kind::Tuple => vec![None; shape.components.len()],
        };
        let str_ = Type::named(self.prelude.str_, Vec::new());
        let count = components(shape).or_defect_at(at)?;
        let mut pieces = Vec::new();
        let mut before = open;
        for ((index, component), name) in (0..count).zip(&shape.components).zip(names) {
            if let Some(name) = name {
                before.push_str(self.symbols.text(*name));
                before.push_str(": ");
            }
            pieces.push(self.text(at, &before)?);
            let field = local(at, index, *component);
            pieces.push(self.component(member, at, *component, &[], str_, vec![field])?);
            ", ".clone_into(&mut before);
        }
        let closing = if count == 0 { empty } else { close.to_owned() };
        pieces.push(self.text(at, &closing)?);
        let concat = self
            .method_key(
                self.prelude.str_concat,
                str_,
                std::slice::from_ref(&str_),
                str_,
            )
            .or_defect_at(at)?;
        let mut pieces = pieces.into_iter();
        let mut result = pieces
            .next()
            .ok_or_else(|| defect("a shape has no text"))
            .or_defect_at(at)?;
        for next in pieces {
            self.work.add(concat.clone());
            result = expr(
                at,
                str_,
                ExprKind::DirectCall(concat.clone(), vec![result, next]),
            );
        }
        Ok(clause(vec![shape.pattern(0)], result))
    }

    /// `equals` or `compare` of two values of one shape: each pair of
    /// components compared by its type's own member, the first deciding
    /// first, joined by `&` or by `Order.or`. Past `&` a pair is compared
    /// only where those before it were equal.
    fn componentwise(
        &mut self,
        member: Symbol,
        at: ModuleSite,
        result_type: Type,
        shape: &Shape,
    ) -> Result<Clause, PassError> {
        let count = components(shape).or_defect_at(at)?;
        let mut compared = Vec::with_capacity(shape.components.len());
        for (index, component) in (0..count).zip(&shape.components) {
            let sides = vec![
                local(at, index, *component),
                local(at, count + index, *component),
            ];
            let others = std::slice::from_ref(component);
            compared.push(self.component(member, at, *component, others, result_type, sides)?);
        }
        let (join, unit) = if Some(member) == self.prelude.compare {
            (Some(self.prelude.order_or), self.prelude.order_eq)
        } else {
            (None, self.prelude.bool_true)
        };
        let join = join
            .map(|join| {
                self.method_key(
                    join,
                    result_type,
                    std::slice::from_ref(&result_type),
                    result_type,
                )
            })
            .transpose()
            .or_defect_at(at)?;
        let mut result = expr(at, result_type, ExprKind::Construct(unit, Vec::new()));
        if let Some(last) = compared.pop() {
            result = last;
            if let Some(join) = &join {
                self.work.add(join.clone());
            }
        }
        // From the last position back, so the first decides first.
        while let Some(earlier) = compared.pop() {
            let joined = match &join {
                Some(join) => ExprKind::DirectCall(join.clone(), vec![earlier, result]),
                None => ExprKind::Connective(Connective::And, Box::new(earlier), Box::new(result)),
            };
            result = expr(at, result_type, joined);
        }
        Ok(clause(vec![shape.pattern(0), shape.pattern(count)], result))
    }

    /// `hash_into` of one shape: each component fed to the hasher beside it
    /// by its type's own `hash_into`, first to last, and the hasher fed.
    fn fed(
        &mut self,
        member: Symbol,
        at: ModuleSite,
        hasher: Type,
        shape: &Shape,
    ) -> Result<Clause, PassError> {
        let count = components(shape).or_defect_at(at)?;
        let mut result = local(at, count, hasher);
        for (index, component) in (0..count).zip(&shape.components) {
            let arguments = vec![local(at, index, *component), result];
            let others = std::slice::from_ref(&hasher);
            result = self.component(member, at, *component, others, hasher, arguments)?;
        }
        let patterns = vec![shape.pattern(0), Pattern::Bind(h::LocalId(count))];
        Ok(clause(patterns, result))
    }

    /// A string literal of `text`.
    fn text(
        &mut self,
        ModuleSite { module, span }: ModuleSite,
        text: &str,
    ) -> Result<Expr, PassError> {
        let literal = crate::blessed::string(text.as_bytes(), self.prelude);
        let str_ = Type::named(self.prelude.str_, Vec::new());
        self.literal(module, span, &literal, str_)
    }

    /// A call of `component`'s own `member`, taking `others` after it and
    /// answering `result_type`, on `arguments`.
    fn component(
        &mut self,
        member: Symbol,
        at: ModuleSite,
        component: Type,
        others: &[Type],
        result_type: Type,
        arguments: Vec<Expr>,
    ) -> Result<Expr, PassError> {
        let call = self
            .implementation(component, member)
            .and_then(|target| self.method_key(target, component, others, result_type))
            .or_defect_at(at)?;
        self.request_at(call.clone(), at)?;
        Ok(expr(at, result_type, ExprKind::DirectCall(call, arguments)))
    }
}

/// How many components `shape` has, as locals count.
fn components(shape: &Shape) -> Result<u32, Defect> {
    u32::try_from(shape.components.len()).map_err(|_| defect("a shape has too many components"))
}

const fn local(at: ModuleSite, index: u32, ty: Type) -> Expr {
    expr(at, ty, ExprKind::Local(h::LocalId(index)))
}

const fn expr(ModuleSite { module, span }: ModuleSite, ty: Type, kind: ExprKind) -> Expr {
    Expr {
        module,
        span,
        ty,
        kind,
    }
}

/// A clause taking `patterns` apart and answering `result`.
const fn clause(patterns: Vec<Pattern>, result: Expr) -> Clause {
    Clause {
        patterns,
        parameters_span: result.span,
        effects: Vec::new(),
        guard: None,
        body: Body {
            bindings: Vec::new(),
            result,
        },
    }
}
