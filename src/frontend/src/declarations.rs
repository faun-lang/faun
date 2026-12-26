//! Group signatures and clauses before checking.
//!
//! Methods enter the function table with their owner. Data declarations retain
//! only type templates.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Serialize};

use crate::ast::Span;
use crate::diagnostic::ModuleSite;
use crate::hir as h;
use crate::unimported::UnimportedConstructor;
use crate::{ModuleId, Symbol};

#[derive(Clone, Debug)]
pub struct Program {
    pub functions: Vec<Function>,
    pub data: HashMap<Symbol, Data>,
    pub visible_methods: HashMap<ModuleId, HashSet<Symbol>>,
    pub visible_constructors: HashMap<ModuleId, HashSet<Symbol>>,
    pub unimported_constructors: HashMap<ModuleId, Vec<UnimportedConstructor>>,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub module: ModuleId,
    pub name: Symbol,
    pub owner: Option<Symbol>,
    pub signature: Option<h::SignatureDecl>,
    pub clauses: Vec<h::Clause>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Data {
    pub module: ModuleId,
    pub span: Span,
    pub name: Symbol,
    pub parameters: Vec<Symbol>,
    pub constructors: Vec<h::ConstructorDecl>,
    pub wrapper: Option<h::WrapperDecl>,
}

impl Data {
    pub(crate) fn constructor_names(&self) -> impl Iterator<Item = Symbol> {
        let declared = self.constructors.iter().map(|found| found.name);
        declared.chain(self.wrapper.iter().map(|wrapper| wrapper.constructor))
    }

    /// Whether nothing says how its values are built.
    pub(crate) const fn is_opaque(&self) -> bool {
        self.constructors.is_empty() && self.wrapper.is_none()
    }
}

pub(crate) struct BoundName<'a> {
    pub(crate) local: h::LocalId,
    pub(crate) scope: &'a h::Body,
}

#[must_use]
#[allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)] // Keep the declaration walk exhaustive in one place.
pub fn normalize(program: h::Program) -> Program {
    let mut output = Program {
        functions: Vec::new(),
        data: HashMap::default(),
        visible_methods: HashMap::default(),
        visible_constructors: HashMap::default(),
        unimported_constructors: HashMap::default(),
    };
    let mut indices = HashMap::default();
    for module in program.modules {
        output
            .visible_methods
            .insert(module.source, module.visible_methods.into_iter().collect());
        output.visible_constructors.insert(
            module.source,
            module.visible_constructors.into_iter().collect(),
        );
        output
            .unimported_constructors
            .insert(module.source, module.unimported_constructors);
        for item in module.items {
            match item {
                h::Item::Data(data) => {
                    for method in data.methods {
                        let item = match method {
                            h::MethodItem::Signature(signature) => h::Item::Signature(signature),
                            h::MethodItem::Clause(clause) => h::Item::Clause(clause),
                        };
                        output.function(module.source, Some(data.name), item, &mut indices);
                    }
                    output.data.insert(
                        data.name,
                        Data {
                            module: module.source,
                            span: data.span,
                            name: data.name,
                            parameters: data.parameters,
                            constructors: data.constructors,
                            wrapper: data.wrapper,
                        },
                    );
                }
                item => output.function(module.source, None, item, &mut indices),
            }
        }
    }
    output
}

impl Program {
    /// The name bound to the value at `at`.
    pub(crate) fn bound_to(&self, at: ModuleSite) -> Option<BoundName<'_>> {
        let bound = |scope: &'_ h::Body| {
            scope.bindings.iter().find_map(|binding| {
                let h::Pattern::Bind(local) = binding.pattern else {
                    return None;
                };
                (binding.value.span == at.span).then_some(local)
            })
        };
        let has_binding = |expression: &h::Expr| matches!(&expression.kind, h::ExprKind::Block(body) if bound(body).is_some());
        let bodies = self
            .functions
            .iter()
            .filter(|function| function.module == at.module)
            .flat_map(|function| &function.clauses)
            .map(|clause| &clause.body);
        let mut found = bodies.filter_map(|body| {
            if bound(body).is_some() {
                return Some(body);
            }
            let block = body.exprs().find_map(|inside| inside.find(&has_binding))?;
            match &block.kind {
                h::ExprKind::Block(body) => Some(body),
                _ => None,
            }
        });
        let scope = found.next()?;
        Some(BoundName {
            local: bound(scope)?,
            scope,
        })
    }

    /// The first expression in `module` that passes `test`.
    pub(crate) fn find_expression(
        &self,
        module: ModuleId,
        test: impl Fn(&h::Expr) -> bool,
    ) -> Option<&h::Expr> {
        self.functions
            .iter()
            .filter(|function| function.module == module)
            .flat_map(|function| &function.clauses)
            .flat_map(|clause| clause.body.exprs().chain(clause.guard.as_ref()))
            .find_map(|expression| expression.find(&test))
    }

    fn function(
        &mut self,
        module: ModuleId,
        owner: Option<Symbol>,
        item: h::Item,
        indices: &mut HashMap<Symbol, usize>,
    ) {
        let name = match &item {
            h::Item::Signature(signature) => signature.name,
            h::Item::Clause(clause) => clause.name,
            h::Item::Data(_) => unreachable!("data's methods are collected separately"),
        };
        let index = *indices.entry(name).or_insert_with(|| {
            let index = self.functions.len();
            self.functions.push(Function {
                module,
                name,
                owner,
                signature: None,
                clauses: Vec::new(),
            });
            index
        });
        let function = &mut self.functions[index];
        match item {
            h::Item::Signature(signature) => function.signature = Some(signature),
            h::Item::Clause(clause) => function.clauses.push(clause),
            h::Item::Data(_) => unreachable!("data's methods are collected separately"),
        }
    }
}
