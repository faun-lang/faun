//! Generates the members that a type requests with a signature and no body.
//!
//! These can be `equals`, `compare`, `inspect` and `hash_into`. The code
//! follows the type's constructors, or the value in a wrapper. A type with
//! `compare` also gets an `equals` that calls it. Generated bodies are checked
//! against their signatures and bounds, as written ones are.

use crate::ast::Arrow;
use crate::ast::{BinaryOp, Span};
use crate::blessed::PreludeIds;
use crate::context::Context;
use crate::declarations as n;
use crate::diagnostic::Diagnostic;
use crate::hir as h;
use faun_diagnostics::definitions::{compare_returns_order, equals_and_compare, underivable};
use rustc_hash::FxHashMap as HashMap;

use crate::{Symbol, Symbols};

/// Adds the requested members, and `equals` for each type with `compare`.
///
/// # Errors
/// Rejects signatures that do not match the structural member and explicit
/// equality on an ordered type.
pub(crate) fn requested(
    mut program: n::Program,
    cx: &mut Context,
) -> Result<n::Program, Diagnostic> {
    ordered(&mut program, cx)?;
    let n::Program {
        functions, data, ..
    } = &mut program;
    for function in functions {
        let (Some(owner), Some(signature)) = (function.owner, &function.signature) else {
            continue;
        };
        if !function.clauses.is_empty() {
            continue;
        }
        let Some(member) = Member::of(signature.spelling, &cx.prelude) else {
            continue;
        };
        let data = &data[&owner];
        match derive(
            data,
            member,
            signature,
            &cx.prelude,
            &cx.symbols,
            &mut cx.sites,
        ) {
            Ok(clauses) => function.clauses = clauses,
            Err(Underivable { expected }) => {
                let member = cx.symbols.text(signature.spelling);
                return Err(underivable(member, &expected)
                    .at_source(cx.source(function.module), signature.span));
            }
        }
    }
    Ok(program)
}

/// Adds an `equals` to each type with `compare`, as `compare(a, b).eq()`. It
/// calls the `eq` of the standard `Order`.
fn ordered(program: &mut n::Program, cx: &mut Context) -> Result<(), Diagnostic> {
    let (Some(compare), Some(equals)) = (cx.prelude.compare, cx.prelude.equals) else {
        return Ok(());
    };
    let members = owned_members(program, &cx.symbols);
    let mut ordered: Vec<(Symbol, usize)> = members
        .iter()
        .filter(|((_, spelling), _)| *spelling == compare)
        .map(|(&(owner, _), &index)| (owner, index))
        .collect();
    ordered.sort_unstable_by_key(|&(_, index)| index);
    for (owner, at) in ordered {
        if let Some(&index) = members.get(&(owner, equals)) {
            let declared = &program.functions[index];
            let type_name = cx.symbols.spelling(owner);
            return Err(equals_and_compare(type_name)
                .at_source(cx.source(declared.module), declared_at(declared)));
        }
        let declared = &program.functions[at];
        if let Some(signature) = &declared.signature
            && let h::SignatureSource::Written { result, .. } = signature.source
            && !matches!(signature.result, h::Type::Hole | h::Type::Function(..))
            && signature.result != h::Type::Named(cx.prelude.order, Vec::new())
        {
            let type_name = cx.symbols.spelling(owner);
            return Err(
                compare_returns_order(type_name).at_source(cx.source(declared.module), result)
            );
        }
        let implied = equals_of(program, cx, at, equals);
        program.functions.push(implied);
    }
    Ok(())
}

fn owned_members(program: &n::Program, symbols: &Symbols) -> HashMap<(Symbol, Symbol), usize> {
    let mut members = HashMap::default();
    for (index, function) in program.functions.iter().enumerate() {
        let Some(owner) = function.owner else {
            continue;
        };
        let spelling = symbols
            .text(function.name)
            .rsplit_once('.')
            .and_then(|(_, spelled)| symbols.find(spelled));
        if let Some(spelling) = spelling {
            members.insert((owner, spelling), index);
        }
    }
    members
}

/// Returns the `equals` that calls the `compare` at index `at`. It has the same
/// parameters and bounds as `compare`.
fn equals_of(program: &n::Program, cx: &mut Context, at: usize, equals: Symbol) -> n::Function {
    let order = &program.functions[at];
    let (module, owner, order_name, span) =
        (order.module, order.owner, order.name, declared_at(order));
    let text = cx.symbols.text(order_name);
    let type_path = text.strip_suffix("compare").unwrap_or(text).to_owned();
    let name = cx.symbols.intern(&format!("{type_path}equals"));
    let order = &program.functions[at];
    let signature = order.signature.as_ref().map(|signature| h::SignatureDecl {
        span: signature.span,
        name,
        spelling: equals,
        parameters: signature.parameters.clone(),
        arrow: Arrow::Pure,
        result: h::Type::Named(cx.prelude.bool_, Vec::new()),
        source: h::SignatureSource::Implied,
        constraints: signature.constraints.clone(),
        marks: h::Marks::default(),
    });
    let clause = equal_order(order_name, name, span, &cx.prelude, &mut cx.sites);
    n::Function {
        module,
        name,
        owner,
        signature,
        clauses: vec![clause],
    }
}

fn declared_at(function: &n::Function) -> Span {
    function.signature.as_ref().map_or_else(
        || {
            function
                .clauses
                .first()
                .map(|clause| clause.span)
                .unwrap_or_default()
        },
        |signature| signature.span,
    )
}

fn equal_order(
    order: Symbol,
    name: Symbol,
    span: Span,
    prelude: &PreludeIds,
    sites: &mut h::Sites,
) -> h::Clause {
    let left = sites.expr(span, h::ExprKind::Local(local(0)));
    let right = sites.expr(span, h::ExprKind::Local(local(1)));
    let order = sites.expr(span, h::ExprKind::Global(order));
    let compared = sites.expr(span, h::ExprKind::Call(Box::new(order), vec![left, right]));
    let eq = sites.expr(span, h::ExprKind::Global(prelude.order_is_eq));
    let result = sites.expr(span, h::ExprKind::Call(Box::new(eq), vec![compared]));
    h::Clause {
        site: sites.fresh(),
        span,
        name,
        patterns: binds(0..2),
        pattern_spans: Vec::new(),
        guard: None,
        body: h::Body {
            bindings: Vec::new(),
            result,
        },
        locals: 2,
        effects: Vec::new(),
    }
}

#[derive(Clone, Copy)]
enum Member {
    Equals,
    Compare,
    ToStr,
    HashInto,
}

impl Member {
    fn of(spelling: Symbol, prelude: &PreludeIds) -> Option<Self> {
        let spelling = Some(spelling);
        if spelling == prelude.equals {
            Some(Self::Equals)
        } else if spelling == prelude.compare {
            Some(Self::Compare)
        } else if spelling == prelude.inspect {
            Some(Self::ToStr)
        } else if spelling == prelude.hash_into {
            Some(Self::HashInto)
        } else {
            None
        }
    }

    /// Returns whether `signature` is the one that this member must have. Each
    /// operand must have the type that is declared.
    fn fits(self, signature: &h::SignatureDecl, data: &n::Data, prelude: &PreludeIds) -> bool {
        let own = |ty: &h::Type| matches!(ty, h::Type::Named(name, _) if *name == data.name);
        let named = |expected_name: Symbol| matches!(&signature.result, h::Type::Named(name, arguments) if *name == expected_name && arguments.is_empty());
        match (self, signature.parameters.as_slice()) {
            (Self::Equals, [a, b]) => own(a) && own(b) && named(prelude.bool_),
            (Self::Compare, [a, b]) => own(a) && own(b) && named(prelude.order),
            (Self::ToStr, [a]) => own(a) && named(prelude.str_),
            (Self::HashInto, [a, hasher @ h::Type::Variable(_)]) => {
                own(a) && signature.result == *hasher
            }
            _ => false,
        }
    }
}

struct Underivable {
    /// The signature that can be derived.
    expected: String,
}

fn derive(
    data: &n::Data,
    member: Member,
    signature: &h::SignatureDecl,
    prelude: &PreludeIds,
    symbols: &Symbols,
    sites: &mut h::Sites,
) -> Result<Vec<h::Clause>, Underivable> {
    let feeds = matches!(member, Member::HashInto) && prelude.write_u64.is_some();
    let fits =
        member.fits(signature, data, prelude) && (feeds || !matches!(member, Member::HashInto));
    if !fits {
        return Err(Underivable {
            expected: derivable_signature(data, member, signature, symbols),
        });
    }
    let mut writer = Writer {
        sites,
        prelude,
        span: signature.span,
        name: signature.name,
        spelling: signature.spelling,
    };
    let clauses = match member {
        Member::ToStr => constructors(data)
            .iter()
            .map(|shape| {
                let text = symbols.spelling(shape.constructor);
                writer.constructor_inspect(shape.constructor, text, shape.arity)
            })
            .collect(),
        Member::Equals => writer.equals(&constructors(data)),
        Member::Compare => writer.compare(&constructors(data)),
        Member::HashInto => writer.hash_into(&constructors(data)),
    };
    Ok(clauses)
}

struct ConstructorShape {
    constructor: Symbol,
    arity: usize,
}

/// Returns the constructors of `data`. A wrapper has one constructor with one
/// field.
fn constructors(data: &n::Data) -> Vec<ConstructorShape> {
    data.wrapper.as_ref().map_or_else(
        || {
            data.constructors
                .iter()
                .map(|constructor| ConstructorShape {
                    constructor: constructor.name,
                    arity: constructor.fields.len(),
                })
                .collect()
        },
        |wrapper| {
            vec![ConstructorShape {
                constructor: wrapper.constructor,
                arity: 1,
            }]
        },
    )
}

fn derivable_signature(
    data: &n::Data,
    member: Member,
    signature: &h::SignatureDecl,
    symbols: &Symbols,
) -> String {
    let mut own = symbols.spelling(data.name).to_owned();
    if !data.parameters.is_empty() {
        let parameters: Vec<&str> = data
            .parameters
            .iter()
            .map(|parameter| symbols.text(*parameter))
            .collect();
        own = format!("{own}({})", parameters.join(", "));
    }
    let expected = match member {
        Member::Equals => format!("({own}, {own}) -> Bool"),
        Member::Compare => format!("({own}, {own}) -> Order"),
        Member::ToStr => format!("{own} -> Str"),
        Member::HashInto => {
            let mut bounds = vec!["Hasher(h)".to_owned()];
            bounds.extend(data.parameters.iter().map(|parameter| {
                let parameter = symbols.text(*parameter);
                format!("{parameter}.hash_into : ({parameter}, h) -> h")
            }));
            format!("({own}, h) -> h where {}", bounds.join(" & "))
        }
    };
    format!("{} : {expected}", symbols.text(signature.spelling))
}

struct Writer<'a> {
    sites: &'a mut h::Sites,
    prelude: &'a PreludeIds,
    span: Span,
    /// The full name of the generated definition. `spelling` is the name of the
    /// member alone, which is also the member called on each field.
    name: Symbol,
    spelling: Symbol,
}

impl Writer<'_> {
    /// Compares the fields if both values have the same constructor. Values
    /// with different constructors are unequal.
    fn equals(&mut self, constructors: &[ConstructorShape]) -> Vec<h::Clause> {
        let mut clauses = Vec::with_capacity(constructors.len() + 1);
        for &ConstructorShape {
            constructor,
            arity: count,
        } in constructors
        {
            let (left, right) = pair(constructor, count);
            let mut result = None;
            for index in 0..count {
                let equal = self.compare_fields(index, count);
                result = Some(match result {
                    None => equal,
                    Some(before) => self.expr(h::ExprKind::Binary(
                        BinaryOp::And,
                        Box::new(before),
                        Box::new(equal),
                    )),
                });
            }
            let result = result
                .unwrap_or_else(|| self.expr(h::ExprKind::Constructor(self.prelude.bool_true)));
            clauses.push(self.clause(vec![left, right], result, count * 2));
        }
        if constructors.len() != 1 {
            let unequal = self.expr(h::ExprKind::Constructor(self.prelude.bool_false));
            clauses.push(self.clause(vec![h::Pattern::Wild, h::Pattern::Wild], unequal, 0));
        }
        clauses
    }

    /// Compares the constructors by the order they are declared in, and then
    /// the fields from first to last.
    fn compare(&mut self, constructors: &[ConstructorShape]) -> Vec<h::Clause> {
        let mut clauses = Vec::with_capacity(constructors.len() * 3);
        for (
            at,
            &ConstructorShape {
                constructor,
                arity: count,
            },
        ) in constructors.iter().enumerate()
        {
            let (left, right) = pair(constructor, count);
            let mut result = None;
            for index in 0..count {
                let order = self.compare_fields(index, count);
                result = Some(match result {
                    None => order,
                    Some(before) => {
                        let or = self.expr(h::ExprKind::Global(self.prelude.order_or));
                        self.expr(h::ExprKind::Call(Box::new(or), vec![before, order]))
                    }
                });
            }
            let result = result
                .unwrap_or_else(|| self.expr(h::ExprKind::Constructor(self.prelude.order_eq)));
            clauses.push(self.clause(vec![left, right], result, count * 2));
            if at + 1 < constructors.len() {
                let any = h::Pattern::Constructor(constructor, vec![h::Pattern::Wild; count]);
                let before = self.expr(h::ExprKind::Constructor(self.prelude.order_less));
                let after = self.expr(h::ExprKind::Constructor(self.prelude.order_greater));
                clauses.push(self.clause(vec![any.clone(), h::Pattern::Wild], before, 0));
                clauses.push(self.clause(vec![h::Pattern::Wild, any], after, 0));
            }
        }
        clauses
    }

    /// Hashes the fields in order. If the type has several constructors, the
    /// index of the constructor is hashed first.
    fn hash_into(&mut self, constructors: &[ConstructorShape]) -> Vec<h::Clause> {
        let write_u64 = self
            .prelude
            .write_u64
            .expect("deriving `hash_into` requires `write_u64`");
        let mut clauses = Vec::with_capacity(constructors.len());
        for (
            at,
            &ConstructorShape {
                constructor,
                arity: count,
            },
        ) in constructors.iter().enumerate()
        {
            let mut fed = self.local(count);
            if constructors.len() > 1 {
                let place = self.expr(h::ExprKind::Number(at.into()));
                fed = self.expr(h::ExprKind::Method(
                    Box::new(fed),
                    write_u64,
                    self.span,
                    vec![place],
                ));
            }
            for index in 0..count {
                let field = self.local(index);
                fed = self.expr(h::ExprKind::Method(
                    Box::new(field),
                    self.spelling,
                    self.span,
                    vec![fed],
                ));
            }
            let patterns = vec![
                h::Pattern::Constructor(constructor, binds(0..count)),
                h::Pattern::Bind(local(count)),
            ];
            clauses.push(self.clause(patterns, fed, count + 1));
        }
        clauses
    }

    /// Shows a value as in `Filled(1, 2)`. A constructor without fields is
    /// shown without parentheses.
    fn constructor_inspect(&mut self, constructor: Symbol, name: &str, count: usize) -> h::Clause {
        let mut parts = Vec::with_capacity(count * 2 + 1);
        if count == 0 {
            parts.push(h::StringPart::Text(name.as_bytes().to_vec()));
        } else {
            for index in 0..count {
                let before = if index == 0 {
                    format!("{name}(")
                } else {
                    ", ".to_owned()
                };
                parts.push(h::StringPart::Text(before.into_bytes()));
                parts.push(h::StringPart::Interpolation(self.field_inspect(index)));
            }
            parts.push(h::StringPart::Text(b")".to_vec()));
        }
        let text = self.expr(h::ExprKind::String(parts));
        let pattern = h::Pattern::Constructor(constructor, binds(0..count));
        self.clause(vec![pattern], text, count)
    }

    fn compare_fields(&mut self, index: usize, count: usize) -> h::Expr {
        let left = self.local(index);
        let right = self.local(count + index);
        self.expr(h::ExprKind::Method(
            Box::new(left),
            self.spelling,
            self.span,
            vec![right],
        ))
    }

    fn field_inspect(&mut self, index: usize) -> h::Expr {
        let field = self.local(index);
        self.expr(h::ExprKind::Method(
            Box::new(field),
            self.spelling,
            self.span,
            Vec::new(),
        ))
    }

    fn local(&mut self, index: usize) -> h::Expr {
        self.expr(h::ExprKind::Local(local(index)))
    }

    const fn expr(&mut self, kind: h::ExprKind) -> h::Expr {
        self.sites.expr(self.span, kind)
    }

    fn clause(&mut self, patterns: Vec<h::Pattern>, result: h::Expr, bound: usize) -> h::Clause {
        h::Clause {
            site: self.sites.fresh(),
            span: self.span,
            name: self.name,
            patterns,
            pattern_spans: Vec::new(),
            guard: None,
            body: h::Body {
                bindings: Vec::new(),
                result,
            },
            locals: u32::try_from(bound).expect("a constructor has fewer than 2^31 fields"),
            effects: Vec::new(),
        }
    }
}

/// Returns the patterns for two values with the same constructor. The locals of
/// the left one's fields are numbered first, then those of the right one's.
fn pair(constructor: Symbol, count: usize) -> (h::Pattern, h::Pattern) {
    (
        h::Pattern::Constructor(constructor, binds(0..count)),
        h::Pattern::Constructor(constructor, binds(count..count * 2)),
    )
}

fn binds(indices: std::ops::Range<usize>) -> Vec<h::Pattern> {
    indices
        .map(|index| h::Pattern::Bind(local(index)))
        .collect()
}

fn local(index: usize) -> h::LocalId {
    h::LocalId(u32::try_from(index).expect("a constructor has fewer than 2^31 fields"))
}
