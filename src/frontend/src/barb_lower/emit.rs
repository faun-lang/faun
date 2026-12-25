use super::{
    Atom, Builder, Connective, Decision, EmitContext, Expr, ExprKind, FnId, HashMap, LocalId,
    Symbol, Type, TypeKind, Unpack, Value, p,
};

/// The values that a match has taken apart. Code inside the match can also use
/// the locals of the enclosing body, which are in `outer`.
struct Scope<'a> {
    values: HashMap<Value, Atom>,
    outer: &'a HashMap<LocalId, Atom>,
}

impl Scope<'_> {
    fn locals(&self, bindings: &HashMap<LocalId, Value>) -> HashMap<LocalId, Atom> {
        let mut locals = self.outer.clone();
        locals.extend(
            bindings
                .iter()
                .map(|(local, value)| (*local, self.values[value])),
        );
        locals
    }

    fn bind(&self, bindings: impl IntoIterator<Item = (Value, Atom)>) -> Self {
        let mut values = self.values.clone();
        values.extend(bindings);
        Self {
            values,
            outer: self.outer,
        }
    }
}

pub(super) fn function(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    decision: &Decision,
    parameters: &[Atom],
) -> Atom {
    let values = parameters
        .iter()
        .enumerate()
        .map(|(index, atom)| (Value(u32::try_from(index).expect("a sane arity")), *atom))
        .collect();
    let scope = Scope {
        values,
        outer: &HashMap::default(),
    };
    emit_decision(context, builder, decision, &scope)
}

fn emit_decision(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    decision: &Decision,
    scope: &Scope<'_>,
) -> Atom {
    match decision {
        Decision::Body { body, locals } => {
            let within = scope.locals(locals);
            emit_body(context, builder, &context.bodies[*body], within)
        }
        Decision::Match {
            subject,
            owner,
            arms,
        } => {
            let owner_id = context.type_ids[owner];
            // Pattern compilation and Barb both use declaration order.
            let mut arms = arms.iter();
            builder.match_(
                scope.values[subject],
                owner_id,
                |builder, constructor, fields| {
                    let arm = arms.next().expect("one match arm per constructor");
                    assert_eq!(
                        context.constructor_ids[&(arm.constructor, *owner)],
                        constructor
                    );
                    let fields = context.arm_fields(builder, *owner, fields);
                    let nested = scope.bind(arm.fields.iter().copied().zip(fields.iter().copied()));
                    emit_decision(context, builder, &arm.decision, &nested)
                },
            )
        }
        Decision::Record {
            subject,
            owner,
            fields,
            decision,
        } => builder.match_(
            scope.values[subject],
            context.type_ids[owner],
            |builder, _, atoms| {
                let nested = scope.bind(fields.iter().copied().zip(atoms.iter().copied()));
                emit_decision(context, builder, decision, &nested)
            },
        ),
        Decision::Let {
            value,
            subject,
            locals,
            decision,
        } => {
            let within = scope.locals(locals);
            let evaluated = emit_body(context, builder, &context.bodies[*subject], within);
            let nested = scope.bind([(*value, evaluated)]);
            emit_decision(context, builder, decision, &nested)
        }
        Decision::Guard {
            condition,
            locals,
            otherwise,
            matched,
        } => {
            let within = scope.locals(locals);
            let condition = emit_body(context, builder, &context.bodies[*condition], within);
            emit_if(
                context,
                builder,
                condition,
                DecisionBranches {
                    yes: matched,
                    no: otherwise,
                },
                scope,
            )
        }
        Decision::Numeral {
            subject,
            number,
            equal,
            otherwise,
        } => {
            if let Some(cases) = dense_run(decision) {
                return emit_dense(context, builder, *subject, &cases, scope);
            }
            let equals = context
                .numerals
                .expect("a numeral's test is written before it is read")
                .equals;
            let known = numeral(context, builder, number);
            let test = builder.call(equals, &[scope.values[subject], known]);
            emit_if(
                context,
                builder,
                test,
                DecisionBranches {
                    yes: equal,
                    no: otherwise,
                },
                scope,
            )
        }
        Decision::Split {
            subject,
            count,
            len,
            take,
            drop,
            front,
            back,
            decision,
        } => {
            let nat_ty = Type::named(context.prelude.nat, Vec::new());
            let count = builder
                .natural(
                    context.type_ids[&nat_ty],
                    &num_bigint::BigUint::from(*count),
                )
                .expect("Nat has a natural's shape");
            let count = builder.known(count);
            let list = scope.values[subject];
            let (len, take, drop) = (
                context.function_ids[len],
                context.function_ids[take],
                context.function_ids[drop],
            );
            let beyond = builder.call(drop, &[list, count]);
            let kept = builder.call(len, &[beyond]);
            let nested = scope.bind([
                (*front, builder.call(take, &[list, kept])),
                (*back, builder.call(drop, &[list, kept])),
            ]);
            emit_decision(context, builder, decision, &nested)
        }
        Decision::Unreachable { subject, ty } => {
            builder.call(context.unreachable_ids[ty], &[scope.values[subject]])
        }
    }
}

/// The shortest run of consecutive numerals that gets a binary search. With
/// fewer, testing each one is as quick.
const SEARCHED: usize = 4;

#[derive(Clone, Copy)]
struct NumeralCase<'d> {
    number: &'d num_bigint::BigUint,
    matched: &'d Decision,
}

struct DenseCases<'d> {
    run: Vec<NumeralCase<'d>>,
    others: Vec<NumeralCase<'d>>,
    rest: &'d Decision,
}

#[derive(Clone, Copy)]
struct NumeralTest {
    subject: Value,
    compare: FnId,
}

struct RemainingCases<'a, 'd> {
    numbered: &'a [NumeralCase<'d>],
    rest: &'d Decision,
}

struct DecisionBranches<'d> {
    yes: &'d Decision,
    no: &'d Decision,
}

/// Finds a run of at least [`SEARCHED`] consecutive numbers in a chain of
/// numeral tests on one value.
///
/// The result has the run in order, the chain's other numbers, and the decision
/// for when none of them matches. If a number is tested twice, its first arm is
/// kept, because the second test could never match.
fn dense_run(decision: &Decision) -> Option<DenseCases<'_>> {
    let Decision::Numeral { subject, .. } = decision else {
        return None;
    };
    let mut cases: Vec<NumeralCase<'_>> = Vec::new();
    let mut at = decision;
    while let Decision::Numeral {
        subject: tested,
        number,
        equal,
        otherwise,
    } = at
    {
        if tested != subject {
            break;
        }
        if !cases.iter().any(|case| case.number == number) {
            cases.push(NumeralCase {
                number,
                matched: equal,
            });
        }
        at = otherwise;
    }
    let mut sorted = cases.clone();
    sorted.sort_by(|a, b| a.number.cmp(b.number));
    // Find the longest run of consecutive numbers.
    let (mut best, mut from) = (0..0, 0);
    for end in 1..=sorted.len() {
        if end == sorted.len() || *sorted[end].number != sorted[end - 1].number + 1u32 {
            if end - from > best.len() {
                best = from..end;
            }
            from = end;
        }
    }
    if best.len() < SEARCHED {
        return None;
    }
    let run = sorted[best].to_vec();
    let (low, high) = (run[0].number, run[run.len() - 1].number);
    let others = cases
        .into_iter()
        .filter(|case| case.number < low || case.number > high)
        .collect();
    Some(DenseCases {
        run,
        others,
        rest: at,
    })
}

/// Emits one test that the value is within the run, followed by a binary
/// search. A run of 16 then takes 5 tests, where testing each number takes up
/// to 16.
///
/// The search doesn't test the last number left, because the value can't be
/// anything else. Outside the run, the chain's other numbers are tested in
/// turn.
fn emit_dense(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    subject: Value,
    DenseCases { run, others, rest }: &DenseCases<'_>,
    scope: &Scope<'_>,
) -> Atom {
    let numerals = context
        .numerals
        .expect("a numeral's test is written before it is read");
    let first = numeral(context, builder, run[0].number);
    let end = numeral(context, builder, &(run[run.len() - 1].number + 1u32));
    let within = builder.call(numerals.within, &[scope.values[&subject], first, end]);
    branch(context, builder, within, |builder, matched| {
        if matched {
            emit_search(
                context,
                builder,
                NumeralTest {
                    subject,
                    compare: numerals.less,
                },
                run,
                scope,
            )
        } else {
            emit_each(
                context,
                builder,
                NumeralTest {
                    subject,
                    compare: numerals.equals,
                },
                RemainingCases {
                    numbered: others,
                    rest,
                },
                scope,
            )
        }
    })
}

/// Tests the value against each number of `numbered` in turn, and emits `rest`
/// if none matches.
fn emit_each(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    test: NumeralTest,
    RemainingCases { numbered, rest }: RemainingCases<'_, '_>,
    scope: &Scope<'_>,
) -> Atom {
    let Some((
        NumeralCase {
            number,
            matched: equal,
        },
        later,
    )) = numbered.split_first()
    else {
        return emit_decision(context, builder, rest, scope);
    };
    let known = numeral(context, builder, number);
    let result = builder.call(test.compare, &[scope.values[&test.subject], known]);
    branch(context, builder, result, |builder, matched| {
        if matched {
            emit_decision(context, builder, equal, scope)
        } else {
            emit_each(
                context,
                builder,
                test,
                RemainingCases {
                    numbered: later,
                    rest,
                },
                scope,
            )
        }
    })
}

/// Halves `run` until one number is left. The value must be known to be within
/// `run`.
fn emit_search(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    test: NumeralTest,
    run: &[NumeralCase<'_>],
    scope: &Scope<'_>,
) -> Atom {
    if let [NumeralCase { matched: only, .. }] = run {
        return emit_decision(context, builder, only, scope);
    }
    let (low, high) = run.split_at(run.len() / 2);
    let pivot = numeral(context, builder, high[0].number);
    let below = builder.call(test.compare, &[scope.values[&test.subject], pivot]);
    branch(context, builder, below, |builder, matched| {
        let half = if matched { low } else { high };
        emit_search(context, builder, test, half, scope)
    })
}

/// Emits `number` as a `Nat` constant.
fn numeral(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    number: &num_bigint::BigUint,
) -> Atom {
    let nat_ty = Type::named(context.prelude.nat, Vec::new());
    let known = builder
        .natural(context.type_ids[&nat_ty], number)
        .expect("Nat has a natural's shape");
    builder.known(known)
}

fn emit_if(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    test: Atom,
    DecisionBranches { yes, no }: DecisionBranches<'_>,
    scope: &Scope<'_>,
) -> Atom {
    branch(context, builder, test, |builder, matched| {
        emit_decision(context, builder, if matched { yes } else { no }, scope)
    })
}

/// Emits a match on the `Bool` `test`. `arm` emits each side, and its flag says
/// whether the test holds there.
fn branch(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    test: Atom,
    mut arm: impl FnMut(&mut Builder<'_>, bool) -> Atom,
) -> Atom {
    let bool_ty = Type::named(context.prelude.bool_, Vec::new());
    let true_id = context.constructor_ids[&(context.prelude.bool_true, bool_ty)];
    builder.match_(
        test,
        context.type_ids[&bool_ty],
        |builder, constructor, _| arm(builder, constructor == true_id),
    )
}

fn emit_body(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    body: &p::Body,
    locals: HashMap<LocalId, Atom>,
) -> Atom {
    emit_bindings(context, builder, &body.bindings, &body.result, locals)
}

/// Emits the bindings in order, then the result.
///
/// A binding `x = value?` becomes a match on the value. The rest of the body
/// goes in the `Ok` arm, and the `Error` arm returns the error at once.
fn emit_bindings(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    bindings: &[p::Binding],
    result: &Expr,
    mut locals: HashMap<LocalId, Atom>,
) -> Atom {
    let Some((binding, rest)) = bindings.split_first() else {
        return emit_expr(context, builder, result, &locals);
    };
    let bind = |locals: &mut HashMap<LocalId, Atom>, value| match binding.unpack {
        Unpack::Ignore => {}
        Unpack::Bind(local) => {
            locals.insert(local, value);
        }
        Unpack::Fields { .. } => unreachable!("an unpack is emitted by `destructure`"),
    };
    let p::Bound::Value(Expr {
        kind: ExprKind::Try(taken),
        ..
    }) = &binding.value
    else {
        let value = emit_bound(context, builder, &binding.value, &locals);
        if !matches!(binding.unpack, Unpack::Ignore | Unpack::Bind(_)) {
            return destructure(
                context,
                builder,
                value,
                &binding.unpack,
                locals,
                &|builder, locals| emit_bindings(context, builder, rest, result, locals),
            );
        }
        bind(&mut locals, value);
        return emit_bindings(context, builder, rest, result, locals);
    };
    let value = emit_expr(context, builder, taken, &locals);
    let (TypeKind::Named(_, taken_types), TypeKind::Named(_, result_types)) =
        (taken.ty.kind(), context.result_type.kind())
    else {
        unreachable!("`?` requires a result operand and a result return type")
    };
    let ok = context.constructor_ids[&(context.prelude.result_ok, taken.ty)];
    builder.match_(
        value,
        context.type_ids[&taken.ty],
        |builder, built, fields| {
            if built == ok {
                let mut locals = locals.clone();
                bind(&mut locals, fields[0]);
                emit_bindings(context, builder, rest, result, locals)
            } else {
                let error = context.widen(builder, fields[0], taken_types[1], result_types[1]);
                context.construct(
                    builder,
                    context.prelude.result_error,
                    context.result_type,
                    &[error],
                )
            }
        },
    )
}

/// Emits the value of a binding. An `if` becomes a match on its condition, and
/// each arm evaluates only its own branch.
fn emit_bound(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    bound: &p::Bound,
    locals: &HashMap<LocalId, Atom>,
) -> Atom {
    match bound {
        p::Bound::Value(value) => emit_expr(context, builder, value, locals),
        // `Value(0)` stands for the subject in the decision. The bodies in it
        // can use the locals of the enclosing body.
        p::Bound::Match { subject, decision } => {
            let tested = emit_expr(context, builder, subject, locals);
            let values = std::iter::once((Value(0), tested)).collect();
            emit_decision(
                context,
                builder,
                decision,
                &Scope {
                    values,
                    outer: locals,
                },
            )
        }
        p::Bound::If { condition, yes, no } => {
            let test = emit_expr(context, builder, condition, locals);
            branch(context, builder, test, |builder, matched| {
                let body = if matched { yes } else { no };
                emit_body(context, builder, body, locals.clone())
            })
        }
    }
}

/// Binds the parts of `value` that `unpack` names, then calls `then`. Pattern
/// compilation has already checked and ordered the unpack.
fn destructure(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    value: Atom,
    unpack: &Unpack,
    mut locals: HashMap<LocalId, Atom>,
    then: &dyn Fn(&mut Builder<'_>, HashMap<LocalId, Atom>) -> Atom,
) -> Atom {
    match unpack {
        Unpack::Ignore => then(builder, locals),
        Unpack::Bind(local) => {
            locals.insert(*local, value);
            then(builder, locals)
        }
        Unpack::Fields { owner, fields } => {
            builder.match_(value, context.type_ids[owner], |builder, _, values| {
                let values = context.arm_fields(builder, *owner, values);
                destructure_each(context, builder, &values, fields, locals.clone(), then)
            })
        }
    }
}

fn destructure_each(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    values: &[Atom],
    fields: &[Unpack],
    locals: HashMap<LocalId, Atom>,
    then: &dyn Fn(&mut Builder<'_>, HashMap<LocalId, Atom>) -> Atom,
) -> Atom {
    let (Some((&value, values)), Some((unpack, fields))) =
        (values.split_first(), fields.split_first())
    else {
        return then(builder, locals);
    };
    destructure(
        context,
        builder,
        value,
        unpack,
        locals,
        &|builder, locals| destructure_each(context, builder, values, fields, locals, then),
    )
}

fn emit_expr(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    expression: &Expr,
    locals: &HashMap<LocalId, Atom>,
) -> Atom {
    let value = emit_value(context, builder, expression, locals);
    if !matches!(expression.kind, ExprKind::Local(_)) {
        context.note_expression(builder, value, expression);
    }
    value
}

fn emit_value(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    expression: &Expr,
    locals: &HashMap<LocalId, Atom>,
) -> Atom {
    match &expression.kind {
        ExprKind::Function(_, never)
        | ExprKind::ConstructorFunction(_, never)
        | ExprKind::Invoke(.., never)
        | ExprKind::Lambda(.., never) => never.absurd(),
        ExprKind::Block(_) => unreachable!("pattern compiling takes a block's bindings out"),
        ExprKind::If(..) | ExprKind::Is(..) | ExprKind::Match(..) => {
            unreachable!("pattern compiling binds each `if` on its own")
        }
        ExprKind::Local(local) => locals[local],
        ExprKind::Natural(magnitude) => {
            let nat = context.type_ids[&Type::named(context.prelude.nat, Vec::new())];
            let constant = builder
                .natural(nat, magnitude)
                .expect("the Nat shape was validated before emission");
            builder.known(constant)
        }
        ExprKind::Bytes(bytes) => {
            let list = context.type_ids[&expression.ty];
            let constant = builder
                .bytes(list, bytes)
                .expect("a byte list's shape was validated before emission");
            builder.known(constant)
        }
        ExprKind::Construct(constructor, fields) => {
            let fields = fields
                .iter()
                .map(|field| emit_expr(context, builder, field, locals))
                .collect::<Vec<_>>();
            context.construct(builder, *constructor, expression.ty, &fields)
        }
        // Evaluate the elements in the order written. Then build the list from
        // its last element, one cell at a time.
        ExprKind::List(elements, rest) => {
            let elements = elements
                .iter()
                .map(|element| emit_expr(context, builder, element, locals))
                .collect::<Vec<_>>();
            let mut list = match rest {
                Some(rest) => emit_expr(context, builder, rest, locals),
                None => context.construct(builder, context.prelude.list_nil, expression.ty, &[]),
            };
            for element in elements.into_iter().rev() {
                list = context.construct(
                    builder,
                    context.prelude.list_cons,
                    expression.ty,
                    &[element, list],
                );
                context.note_expression(builder, list, expression);
            }
            list
        }
        // Evaluate the fields in the order written, then put them in the order
        // of the record's type.
        ExprKind::Record(fields) => {
            let compiled_fields = fields
                .iter()
                .map(|(name, field)| (*name, emit_expr(context, builder, field, locals)))
                .collect::<Vec<_>>();
            let TypeKind::Record(layout) = expression.ty.kind() else {
                unreachable!("a record expression builds a record")
            };
            let fields: Vec<_> = layout
                .iter()
                .map(|(name, _)| {
                    compiled_fields
                        .iter()
                        .find(|(found, _)| found == name)
                        .map(|(_, field)| *field)
                        .expect("a record expression gives each field of its type")
                })
                .collect();
            builder.con(context.record_constructor_ids[&expression.ty], &fields)
        }
        ExprKind::Tuple(members) => {
            let members: Vec<_> = members
                .iter()
                .map(|member| emit_expr(context, builder, member, locals))
                .collect();
            builder.con(context.record_constructor_ids[&expression.ty], &members)
        }
        // Take the copied record apart and build it again with the
        // replacements. The record is written last but emitted first. Pattern
        // compilation has moved effects into earlier bindings where that would
        // matter.
        ExprKind::Update(base, fields) => {
            let record = emit_expr(context, builder, base, locals);
            let replaced: Vec<_> = fields
                .iter()
                .map(|(name, field)| (*name, emit_expr(context, builder, field, locals)))
                .collect();
            let TypeKind::Record(layout) = expression.ty.kind() else {
                unreachable!("an update builds a record")
            };
            let constructor = context.record_constructor_ids[&expression.ty];
            // A wrapper stores the fields of its record directly, in the same
            // order.
            builder.match_(record, context.type_ids[&base.ty], |builder, _, fields| {
                let rebuilt: Vec<_> = layout
                    .iter()
                    .zip(fields)
                    .map(|((name, _), kept)| {
                        replaced
                            .iter()
                            .find(|(found, _)| found == name)
                            .map_or(*kept, |(_, value)| *value)
                    })
                    .collect();
                builder.con(constructor, &rebuilt)
            })
        }
        ExprKind::Project(receiver, field) => {
            let atom = emit_expr(context, builder, receiver, locals);
            emit_projection(context, builder, atom, receiver.ty, *field)
        }
        // `left & right` is `False` if `left` is, and `left | right` is `True`
        // if `left` is. Only otherwise is `right` evaluated.
        ExprKind::Connective(connective, left, right) => {
            let decided = match connective {
                Connective::And => context.prelude.bool_false,
                Connective::Or => context.prelude.bool_true,
            };
            let decided = context.constructor_ids[&(decided, left.ty)];
            let left_value = emit_expr(context, builder, left, locals);
            builder.match_(
                left_value,
                context.type_ids[&left.ty],
                |builder, built, _| {
                    if built == decided {
                        builder.con(decided, &[])
                    } else {
                        emit_expr(context, builder, right, locals)
                    }
                },
            )
        }
        ExprKind::DirectCall(key, arguments) => {
            let arguments = arguments
                .iter()
                .map(|argument| emit_expr(context, builder, argument, locals))
                .collect::<Vec<_>>();
            builder.call(context.function_ids[key], &arguments)
        }
        ExprKind::Widen(value) => {
            let atom = emit_expr(context, builder, value, locals);
            context.widen(builder, atom, value.ty, expression.ty)
        }
        ExprKind::Try(_) => unreachable!("every `?` is bound on its own before emission"),
        // Pattern compilation leaves a `return` only where the function ends,
        // so the value is the function's result.
        ExprKind::Return(value) => emit_expr(context, builder, value, locals),
    }
}

fn emit_projection(
    context: &EmitContext<'_>,
    builder: &mut Builder<'_>,
    receiver: Atom,
    receiver_ty: Type,
    field: Symbol,
) -> Atom {
    if let TypeKind::Record(fields) = receiver_ty.kind() {
        let index = fields
            .iter()
            .position(|(name, _)| *name == field)
            .expect("checked projection names a record field");
        return builder.match_(receiver, context.type_ids[&receiver_ty], |_, _, values| {
            values[index]
        });
    }
    // A wrapper stores the fields of its record directly.
    let TypeKind::Record(fields) = context.record_wrappers[&receiver_ty].record.kind() else {
        unreachable!("record wrappers map to record types")
    };
    let index = fields
        .iter()
        .position(|(name, _)| *name == field)
        .expect("checked projection names a record field");
    builder.match_(receiver, context.type_ids[&receiver_ty], |_, _, values| {
        values[index]
    })
}
