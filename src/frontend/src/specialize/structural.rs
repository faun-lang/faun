//! Generates the members that a closed record, a tuple or a tag row has without
//! a declaration: `equals`, `inspect` and `hash_into`, and `compare` for a
//! tuple.
//!
//! Specialization generates each one for a concrete type, and it calls the
//! members of the types of the components. The members of a declared type are
//! generated earlier, by [`crate::derive`]. The checker can then compare them
//! with the signature and bounds that the program writes. A structural type has
//! no such signature, and the types of its components are known only here.

use super::{
    Body, Clause, Connective, Definition, Expr, ExprKind, Function, FunctionKey, Pattern,
    Specializer, Type, TypeKind, defect,
};
use crate::Symbol;
use crate::ast::Arrow;
use crate::check::Ty;
use crate::diagnostic::{Defect, LocateDefect, ModuleSite, PassError};
use crate::hir as h;
use crate::literal::{IntegerLiteral, Notation, Sign};

/// One way to build a value of a structural type: a tag of a row, a tuple or a
/// record. `components` are the types of its parts.
///
/// A record's fields are sorted by name, as in its type. It is compared, hashed
/// and shown in that order, whatever order the source used.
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
    /// The shapes of `ty`: one for each tag of a row, and one for a tuple or a
    /// record.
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

    /// A pattern that binds the components to the locals from `first` on.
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
    /// Returns whether `name` is a member that the type of the first parameter
    /// has without a declaration.
    ///
    /// A tag row has no `compare`. This accepts `compare` for a record too, but
    /// the checker rejects such a call before specialization.
    pub(super) fn is_structural(&self, name: Symbol, parameters: &[Type]) -> bool {
        match parameters.first().map(|ty| ty.kind()) {
            Some(TypeKind::Record(_) | TypeKind::Tuple(_)) => self.is_product_member(name),
            Some(TypeKind::Variants(_)) => self.is_row_member(name),
            _ => false,
        }
    }

    pub(super) fn is_product_member(&self, name: Symbol) -> bool {
        self.is_row_member(name) || self.prelude.compare == Some(name)
    }

    pub(super) fn is_row_member(&self, name: Symbol) -> bool {
        let prelude = self.prelude;
        [prelude.equals, prelude.inspect, prelude.hash_into].contains(&Some(name))
    }

    /// The type of a structural member. Only `hash_into` needs a type besides
    /// its owner, which is the type of its hasher.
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

    /// Generates the structural member that `key` names. Its code is located at
    /// `at`, the first use of the member.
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
            // Two values with different tags are unequal. A row of one tag has
            // no such values.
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

    /// The clause of `inspect` for one shape. It shows a tag as `Invalid(3)`, a
    /// tuple as `(1, "a")`, and a record as `{x: 1, y: 2}` with its fields
    /// sorted by name.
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

    /// The clause of `equals` or `compare` for one shape. It compares each pair
    /// of components, and the first pair that differs decides the result.
    ///
    /// `&` joins the results of `equals`, and `Order.or` those of `compare`.
    /// `&` compares a pair only if the pairs before it were equal.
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
        // Join from the last pair backwards, so that the first pair decides
        // first.
        while let Some(earlier) = compared.pop() {
            let joined = match &join {
                Some(join) => ExprKind::DirectCall(join.clone(), vec![earlier, result]),
                None => ExprKind::Connective(Connective::And, Box::new(earlier), Box::new(result)),
            };
            result = expr(at, result_type, joined);
        }
        Ok(clause(vec![shape.pattern(0), shape.pattern(count)], result))
    }

    /// The clause of `hash_into` for one shape. It feeds the hasher a word for
    /// the tag's name and then each component in order.
    fn fed(
        &mut self,
        member: Symbol,
        at: ModuleSite,
        hasher: Type,
        shape: &Shape,
    ) -> Result<Clause, PassError> {
        let count = components(shape).or_defect_at(at)?;
        let mut result = local(at, count, hasher);
        if let Kind::Tag(label) = shape.kind {
            result = self.tag_fed(label, at, result)?;
        }
        for (index, component) in (0..count).zip(&shape.components) {
            let arguments = vec![local(at, index, *component), result];
            let others = std::slice::from_ref(&hasher);
            result = self.component(member, at, *component, others, hasher, arguments)?;
        }
        let patterns = vec![shape.pattern(0), Pattern::Bind(h::LocalId(count))];
        Ok(clause(patterns, result))
    }

    /// Feeds `hasher` the word for `label`. The word must be the same in every
    /// row, even in a row of one tag. A map can be returned at a wider row,
    /// which converts its keys but keeps its index.
    fn tag_fed(&mut self, label: Symbol, at: ModuleSite, hasher: Expr) -> Result<Expr, PassError> {
        let ModuleSite { module, span } = at;
        let ty = hasher.ty;
        let (write_u64, u64_) = self
            .prelude
            .write_u64
            .zip(self.prelude.u64_())
            .ok_or_else(|| defect("nothing declares `write_u64`, which hashes a tag"))
            .or_defect_at(at)?;
        let word = Type::named(u64_, Vec::new());
        let numeral = IntegerLiteral {
            magnitude: name_word(self.symbols.text(label)).into(),
            sign: Sign::Nonnegative,
            notation: Notation::Numeric,
        };
        let numeral = self.natural_numeral(module, span, numeral, word)?;
        self.component(write_u64, at, ty, &[word], ty, vec![hasher, numeral])
    }

    fn text(
        &mut self,
        ModuleSite { module, span }: ModuleSite,
        text: &str,
    ) -> Result<Expr, PassError> {
        let literal = crate::blessed::string(text.as_bytes(), self.prelude);
        let str_ = Type::named(self.prelude.str_, Vec::new());
        self.literal(module, span, &literal, str_)
    }

    /// Calls the `member` of the type `component` with `arguments`. `others`
    /// are the types of the arguments after the first.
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

/// The word that a tag's name feeds a hasher, which is its 64-bit FNV-1a hash.
/// Two names can share a word, because `equals` still tells their tags apart.
fn name_word(name: &str) -> u64 {
    name.bytes().fold(0xcbf2_9ce4_8422_2325, |word, byte| {
        (word ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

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

#[cfg(test)]
mod tests {
    use super::name_word;

    /// The published FNV-1a test vectors. The words must be the same on every
    /// machine, so that builds are too.
    #[test]
    fn a_name_has_one_word() {
        assert_eq!(name_word(""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(name_word("a"), 0xaf63_dc4c_8601_ec8c);
        assert_eq!(name_word("foobar"), 0x8594_4171_f739_67e8);
    }
}
