//! Evaluates the conversions of numerals at compile time.
//!
//! Each `from_nat` is specialized with everything it calls and lowered to Barb
//! once. Barb's constant evaluator then runs it for each numeral that needs it.

use std::cell::RefCell;
use std::rc::Rc;

use barb::{ConstEvalError, ConstEvaluator, Constant, ConstantView, CtorId, FnId};
use num_bigint::BigUint;
use rustc_hash::FxHashMap as HashMap;

use crate::Symbol;
use crate::blessed::LiteralExpr;
use crate::context::Context;
use crate::diagnostic::{ModuleSite, PassError, defect};
use crate::specialize::FunctionKey;
use crate::typed as t;
use faun_diagnostics::literals::{
    conversion_needs_run_time, conversion_of_own_numeral, conversion_takes_too_long,
    unreadable_conversion,
};

pub(crate) struct Narrowings<'a> {
    program: &'a t::Program,
    cx: &'a Context,
    /// Specializing a conversion uses the same definitions as the caller.
    pub(crate) definitions: Rc<HashMap<Symbol, &'a t::Function>>,
    /// An entry is `None` while its function is being compiled. Finding such an
    /// entry means that the conversion needs itself.
    compiled_functions: RefCell<HashMap<FunctionKey, Option<Rc<Narrowing>>>>,
}

struct Narrowing {
    results: RefCell<HashMap<BigUint, Narrowed>>,
    evaluator: ConstEvaluator,
    function: FnId,
    constructors: HashMap<CtorId, Symbol>,
}

#[derive(Clone, Debug)]
pub(crate) enum Narrowed {
    Value(LiteralExpr),
    /// The conversion returned this `Error`, shown as Faun code.
    Rejected(String),
}

impl<'a> Narrowings<'a> {
    pub(crate) fn new(program: &'a t::Program, cx: &'a Context) -> Self {
        Self {
            program,
            cx,
            compiled_functions: RefCell::default(),
            definitions: Rc::new(program.functions.iter().map(|f| (f.name, f)).collect()),
        }
    }

    /// Runs the conversion `key` on the numeral `written`.
    ///
    /// # Errors
    /// Reports recursive conversion, calls outside the program, or work beyond
    /// the numeral evaluation budget.
    pub(crate) fn evaluate(
        self: &Rc<Self>,
        key: &FunctionKey,
        shown: &str,
        written: &BigUint,
        at: ModuleSite,
    ) -> Result<Narrowed, PassError> {
        let narrowing = self.narrowing(key, shown, at)?;
        if let Some(found) = narrowing.results.borrow().get(written) {
            return Ok(found.clone());
        }
        let constant = narrowing
            .evaluator
            .evaluate(narrowing.function, std::slice::from_ref(written))
            .map_err(|error| {
                let written = written.to_string();
                match error {
                    ConstEvalError::NeedsRuntime => conversion_needs_run_time(shown, &written),
                    ConstEvalError::Limit(_) => conversion_takes_too_long(shown, &written),
                }
                .at(at.module, at.span)
            })?;
        let constant = narrowing.evaluator.view(&constant);
        let ok =
            narrowing.constructors.get(&constant.constructor()) == Some(&self.cx.prelude.result_ok);
        let result = match (ok, constant.view()) {
            (true, ConstantView::Constructor(view)) => {
                let fields = view.fields();
                let [value] = fields.as_slice() else {
                    return Err(defect("`Ok` does not contain exactly one value").at(at));
                };
                Narrowed::Value(narrowing.literal(*value).ok_or_else(|| {
                    unreadable_conversion(shown, &written.to_string()).at(at.module, at.span)
                })?)
            }
            _ => Narrowed::Rejected(narrowing.shown(constant, self.cx)),
        };
        narrowing
            .results
            .borrow_mut()
            .insert(written.clone(), result.clone());
        Ok(result)
    }

    fn narrowing(
        self: &Rc<Self>,
        key: &FunctionKey,
        shown: &str,
        at: ModuleSite,
    ) -> Result<Rc<Narrowing>, PassError> {
        match self.compiled_functions.borrow().get(key) {
            Some(Some(compiled)) => return Ok(Rc::clone(compiled)),
            Some(None) => {
                return Err(conversion_of_own_numeral(shown).at(at.module, at.span));
            }
            None => {}
        }
        self.compiled_functions
            .borrow_mut()
            .insert(key.clone(), None);
        let compiled = Rc::new(self.compile(key, at)?);
        self.compiled_functions
            .borrow_mut()
            .insert(key.clone(), Some(Rc::clone(&compiled)));
        Ok(compiled)
    }

    fn compile(self: &Rc<Self>, key: &FunctionKey, at: ModuleSite) -> Result<Narrowing, PassError> {
        let cx = self.cx;
        let program = crate::specialize::monomorphize_definition(
            self.program,
            cx,
            key.clone(),
            Rc::clone(self),
        )?;
        crate::second_class::check(&program, self.program, &cx.package, &cx.symbols)?;
        let program = crate::callbacks::lower(program)?;
        let program = crate::pattern_compile::compile(program, cx)?;
        let lowered = crate::barb_lower::lower_definition(&program, cx)?;
        let function = lowered.program.entry();
        let evaluator = ConstEvaluator::new(lowered.program)
            .map_err(|error| defect(error.to_string()).at(at))?;
        Ok(Narrowing {
            results: RefCell::default(),
            evaluator,
            function,
            constructors: lowered.constructors,
        })
    }
}

impl Narrowing {
    /// Returns the value as a literal, if it consists only of naturals and
    /// declared constructors.
    fn literal(&self, value: Constant<'_>) -> Option<LiteralExpr> {
        match value.view() {
            ConstantView::Natural(natural) => Some(LiteralExpr::Natural(natural.to_biguint())),
            ConstantView::Constructor(view) => Some(LiteralExpr::Construct(
                *self.constructors.get(&value.constructor())?,
                view.fields()
                    .into_iter()
                    .map(|field| self.literal(field))
                    .collect::<Option<_>>()?,
            )),
            ConstantView::Spine(_) => None,
        }
    }

    fn shown(&self, value: Constant<'_>, cx: &Context) -> String {
        match value.view() {
            ConstantView::Natural(natural) => natural.to_biguint().to_string(),
            ConstantView::Constructor(view) => {
                let name = self
                    .constructors
                    .get(&value.constructor())
                    .map_or("_", |name| cx.symbols.spelling(*name));
                let fields: Vec<_> = view
                    .fields()
                    .into_iter()
                    .map(|field| self.shown(field, cx))
                    .collect();
                if fields.is_empty() {
                    name.to_owned()
                } else {
                    format!("{name}({})", fields.join(", "))
                }
            }
            ConstantView::Spine(_) => "[..]".to_owned(),
        }
    }
}
