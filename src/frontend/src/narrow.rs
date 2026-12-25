//! Evaluate numeral conversions at compile time.
//!
//! Specialize each `from_nat` with its dependencies and lower it to Barb once.
//! Use Barb's constant evaluator for each requested numeral.

use std::cell::RefCell;
use std::rc::Rc;

use barb::{ConstEvalError, ConstEvaluator, Constant, ConstantView, CtorId, FnId};
use num_bigint::BigUint;
use rustc_hash::FxHashMap as HashMap;

use crate::Symbol;
use crate::blessed::LiteralExpr;
use crate::context::Context;
use crate::declarations::Data;
use crate::diagnostic::{ModuleSite, PassError, defect};
use crate::specialize::FunctionKey;
use crate::typed as t;
use faun_diagnostics::literals::{
    conversion_needs_run_time, conversion_of_own_numeral, conversion_takes_too_long,
    unreadable_conversion,
};

/// The program's definitions and types are shared with each conversion's own
/// specializer.
pub(crate) struct Narrowings<'a> {
    pub(crate) program: &'a t::Program,
    pub(crate) definitions: Rc<HashMap<Symbol, &'a t::Function>>,
    pub(crate) data: Rc<HashMap<Symbol, Data>>,
    cx: &'a Context,
    /// An empty cache entry marks a function being compiled and detects a
    /// conversion that reaches itself.
    compiled_functions: RefCell<HashMap<FunctionKey, Option<Rc<Narrowing>>>>,
    results: RefCell<HashMap<(FunctionKey, BigUint), Narrowed>>,
}

struct Narrowing {
    evaluator: ConstEvaluator,
    function: FnId,
    constructors: HashMap<CtorId, Symbol>,
}

#[derive(Clone, Debug)]
pub(crate) enum Narrowed {
    Value(LiteralExpr),
    /// Render the conversion's `Error` in source notation.
    Rejected(String),
}

impl<'a> Narrowings<'a> {
    pub(crate) fn new(program: &'a t::Program, cx: &'a Context) -> Self {
        let named = |function: &'a t::Function| (function.name, function);
        Self {
            program,
            definitions: Rc::new(program.functions.iter().map(named).collect()),
            data: Rc::new(program.data.clone()),
            cx,
            compiled_functions: RefCell::default(),
            results: RefCell::default(),
        }
    }

    /// Evaluate a numeral's conversion.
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
        let cached = (key.clone(), written.clone());
        if let Some(found) = self.results.borrow().get(&cached) {
            return Ok(found.clone());
        }
        let narrowing = self.narrowing(key, shown, at)?;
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
        self.results.borrow_mut().insert(cached, result.clone());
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
        let program = crate::specialize::monomorphize_definition(cx, key.clone(), Rc::clone(self))?;
        crate::second_class::check(&program, self.program, &cx.package, &cx.symbols)?;
        let program = crate::callbacks::lower(program)?;
        let program = crate::pattern_compile::compile(program, cx)?;
        let lowered = crate::barb_lower::lower_definition(&program, cx)?;
        let function = lowered.program.entry();
        let evaluator = ConstEvaluator::new(lowered.program)
            .map_err(|error| defect(error.to_string()).at(at))?;
        Ok(Narrowing {
            evaluator,
            function,
            constructors: lowered.constructors,
        })
    }
}

impl Narrowing {
    /// Convert only values composed of naturals and declared constructors.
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
