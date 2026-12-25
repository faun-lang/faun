//! Finds the types and helpers that all bodies need, before Barb IDs are
//! assigned.

use super::{
    Context, Decision, Defect, Expr, ExprKind, HashMap, LocateDefect, PassError, StepError, Symbol,
    Type, TypeKind, defect, p,
};
use crate::declarations::Data;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Plan {
    pub(super) types: BTreeSet<Type>,
    pub(super) named: HashMap<Type, Vec<(Symbol, Vec<Type>)>>,
    pub(super) record_wrappers: HashMap<Type, RecordWrapper>,
    pub(super) widenings: BTreeMap<(Type, Type), Vec<Widening>>,
    pub(super) unreachables: BTreeSet<Type>,
    pub(super) needs_numerals: bool,
}

pub(super) fn discover(program: &p::Program, cx: &Context) -> Result<Plan, PassError> {
    let mut collector = Collector {
        cx,
        data: &program.data,
        bodies: &program.bodies,
        plan: Plan::default(),
        unexpanded: Vec::new(),
    };
    for function in &program.functions {
        collector
            .discover_in(function)
            .or_defect_at(function.site)?;
    }
    Ok(collector.plan)
}

struct Collector<'a> {
    cx: &'a Context,
    data: &'a HashMap<Symbol, Data>,
    bodies: &'a p::Bodies,
    plan: Plan,
    unexpanded: Vec<Type>,
}

pub(super) struct RecordWrapper {
    pub(super) constructor: Symbol,
    pub(super) record: Type,
}

pub(super) struct Widening {
    pub(super) constructor: Option<Symbol>,
    pub(super) fields: Vec<FieldWidening>,
}

pub(super) struct FieldWidening {
    pub(super) source: Type,
    pub(super) target: Type,
}

fn pair_fields(source: Vec<Type>, target: impl IntoIterator<Item = Type>) -> Vec<FieldWidening> {
    source
        .into_iter()
        .zip(target)
        .map(|(source, target)| FieldWidening { source, target })
        .collect()
}

impl Collector<'_> {
    fn discover_in(&mut self, function: &p::Function) -> Result<(), StepError> {
        let result = function.key.signature.result;
        for parameter in &function.key.signature.parameters {
            self.collect_type(*parameter)?;
        }
        self.collect_type(result)?;
        if let p::Definition::Body(decision) = &function.definition {
            self.collect_decision(decision, result)?;
        }
        // A declared type can introduce more declared types through its fields.
        while let Some(ty) = self.unexpanded.pop() {
            let TypeKind::Named(name, _) = ty.kind() else {
                continue;
            };
            let constructors = ty.constructors(self.data, &self.cx.symbols)?;
            for (_, fields) in &constructors {
                for field in fields {
                    self.collect_type(*field)?;
                }
            }
            if self.data[name].representation.wrapper().is_some()
                && let [(constructor, fields)] = constructors.as_slice()
                && let [field] = fields.as_slice()
                && matches!(field.kind(), TypeKind::Record(_))
            {
                self.plan.record_wrappers.insert(
                    ty,
                    RecordWrapper {
                        constructor: *constructor,
                        record: *field,
                    },
                );
            } else {
                self.plan.named.insert(ty, constructors);
            }
        }
        Ok(())
    }

    fn collect_decision(
        &mut self,
        decision: &Decision,
        result_type: Type,
    ) -> Result<(), StepError> {
        match decision {
            Decision::Body { body, .. } => self.collect_body(&self.bodies[*body], result_type)?,
            Decision::Match { owner, arms, .. } => {
                self.collect_type(*owner)?;
                for arm in arms {
                    self.collect_decision(&arm.decision, result_type)?;
                }
            }
            Decision::Record {
                owner, decision, ..
            } => {
                self.collect_type(*owner)?;
                self.collect_decision(decision, result_type)?;
            }
            Decision::Let {
                subject, decision, ..
            } => {
                self.collect_body(&self.bodies[*subject], result_type)?;
                self.collect_decision(decision, result_type)?;
            }
            Decision::Guard {
                condition,
                otherwise,
                matched: yes,
                ..
            } => {
                self.collect_body(&self.bodies[*condition], result_type)?;
                self.collect_decision(otherwise, result_type)?;
                self.collect_decision(yes, result_type)?;
            }
            Decision::Numeral {
                equal, otherwise, ..
            } => {
                self.plan.needs_numerals = true;
                self.collect_type(Type::named(self.cx.prelude.bool_, Vec::new()))?;
                self.collect_decision(equal, result_type)?;
                self.collect_decision(otherwise, result_type)?;
            }
            Decision::Split { decision, .. } => {
                self.collect_type(Type::named(self.cx.prelude.nat, Vec::new()))?;
                self.collect_decision(decision, result_type)?;
            }
            Decision::Unreachable { ty, .. } => {
                self.collect_type(Type::empty())?;
                self.plan.unreachables.insert(*ty);
            }
        }
        Ok(())
    }

    fn collect_body(&mut self, body: &p::Body, result_type: Type) -> Result<(), StepError> {
        for binding in &body.bindings {
            match &binding.value {
                p::Bound::Value(value) => self.collect_expr(value, result_type)?,
                p::Bound::Match { subject, decision } => {
                    self.collect_expr(subject, result_type)?;
                    self.collect_decision(decision, result_type)?;
                }
                p::Bound::If { condition, yes, no } => {
                    self.collect_expr(condition, result_type)?;
                    self.collect_body(yes, result_type)?;
                    self.collect_body(no, result_type)?;
                }
            }
        }
        Ok(self.collect_expr(&body.result, result_type)?)
    }

    fn collect_expr(&mut self, expression: &Expr, result_type: Type) -> Result<(), PassError> {
        self.collect_within(expression, result_type)
            .or_defect_at(expression.site())
    }

    fn collect_within(&mut self, expression: &Expr, result_type: Type) -> Result<(), StepError> {
        self.collect_type(expression.ty)?;
        match &expression.kind {
            ExprKind::Function(_, never)
            | ExprKind::ConstructorFunction(_, never)
            | ExprKind::Invoke(.., never)
            | ExprKind::Lambda(.., never) => never.absurd(),
            ExprKind::Block(_) => unreachable!("pattern compiling takes a block's bindings out"),
            ExprKind::If(..) | ExprKind::Is(..) | ExprKind::Match(..) => {
                unreachable!("pattern compiling binds each `if` on its own")
            }
            ExprKind::Local(_) | ExprKind::Natural(_) | ExprKind::Bytes(_) => {}
            ExprKind::Construct(_, fields)
            | ExprKind::DirectCall(_, fields)
            | ExprKind::Tuple(fields) => {
                for field in fields {
                    self.collect_expr(field, result_type)?;
                }
            }
            ExprKind::List(elements, rest) => {
                for element in elements.iter().chain(rest.as_deref()) {
                    self.collect_expr(element, result_type)?;
                }
            }
            ExprKind::Connective(_, left, right) => {
                self.collect_expr(left, result_type)?;
                self.collect_expr(right, result_type)?;
            }
            ExprKind::Record(fields) => {
                for (_, field) in fields {
                    self.collect_expr(field, result_type)?;
                }
            }
            ExprKind::Update(base, fields) => {
                self.collect_expr(base, result_type)?;
                for (_, field) in fields {
                    self.collect_expr(field, result_type)?;
                }
            }
            ExprKind::Project(value, _) | ExprKind::Return(value) => {
                self.collect_expr(value, result_type)?;
            }
            // An early `Error` may need widening to the function's result type.
            ExprKind::Try(value) => {
                self.collect_expr(value, result_type)?;
                if let (TypeKind::Named(_, taken), TypeKind::Named(_, result_types)) =
                    (value.ty.kind(), result_type.kind())
                    && let ([_, from], [_, to]) = (taken.as_slice(), result_types.as_slice())
                {
                    self.collect_type(result_type)?;
                    self.collect_widening(*from, *to)?;
                }
            }
            ExprKind::Widen(value) => {
                self.collect_expr(value, result_type)?;
                self.collect_widening(value.ty, expression.ty)?;
            }
        }
        Ok(())
    }

    fn collect_widening(&mut self, from: Type, to: Type) -> Result<(), Defect> {
        if from == to || self.plan.widenings.contains_key(&(from, to)) {
            return Ok(());
        }
        // Insert the conversion before its cases are known, because a recursive
        // field can refer to it.
        self.plan.widenings.insert((from, to), Vec::new());
        self.collect_type(from)?;
        self.collect_type(to)?;
        let cases = self.widening_fields(from, to)?;
        for field in cases.iter().flat_map(|case| &case.fields) {
            self.collect_widening(field.source, field.target)?;
        }
        self.plan.widenings.insert((from, to), cases);
        Ok(())
    }

    fn widening_fields(&self, from: Type, to: Type) -> Result<Vec<Widening>, Defect> {
        if let (Some(source), Some(target)) = (from.members(), to.members()) {
            return Ok(vec![Widening {
                constructor: None,
                fields: pair_fields(source, target),
            }]);
        }
        let target = to.constructors(self.data, &self.cx.symbols)?;
        from.constructors(self.data, &self.cx.symbols)?
            .into_iter()
            .map(|(constructor, fields)| {
                let (_, widened) = target
                    .iter()
                    .find(|(found, _)| *found == constructor)
                    .ok_or_else(|| {
                        defect("a widened type lacks one of its source's constructors")
                    })?;
                Ok(Widening {
                    constructor: Some(constructor),
                    fields: pair_fields(fields, widened.iter().copied()),
                })
            })
            .collect()
    }

    fn collect_type(&mut self, ty: Type) -> Result<(), Defect> {
        if !self.plan.types.insert(ty) {
            return Ok(());
        }
        match ty.kind() {
            TypeKind::Named(name, _) => {
                if !self.data.contains_key(name) {
                    return Err(defect(format!(
                        "type `{}` has no data declaration",
                        self.cx.symbols.text(*name)
                    )));
                }
                self.unexpanded.push(ty);
            }
            TypeKind::Function(..) => {
                return Err(defect(
                    "a function is never a value once its callbacks are specialized",
                ));
            }
            TypeKind::Variants(tags) => {
                for field in tags.iter().flat_map(|(_, fields)| fields) {
                    self.collect_type(*field)?;
                }
            }
            TypeKind::Record(fields) => {
                for (_, field) in fields {
                    self.collect_type(*field)?;
                }
            }
            TypeKind::Tuple(members) => {
                for member in members {
                    self.collect_type(*member)?;
                }
            }
        }
        Ok(())
    }
}
