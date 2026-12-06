//! What a type's `from_nat` answers for a number written, worked out where
//! the numeral is compiled.
//!
//! A numeral at a type other than `Nat` is that type's `from_nat` of the
//! number: the value it answers `Ok` with, and refused where it answers
//! `Err`. Nothing but the definition says which numbers its type takes, so
//! the definition is run: specialized with what it reaches, lowered to
//! Barb once, and asked there for each number, by the evaluator Barb folds
//! constants with.

use std::cell::RefCell;
use std::rc::Rc;

use barb::{ConstEvalError, ConstEvaluator, Constant, ConstantView, CtorId, FnId};
use num_bigint::BigUint;
use rustc_hash::FxHashMap as HashMap;

use crate::Symbol;
use crate::blessed::LiteralExpr;
use crate::context::Context;
use crate::diagnostic::PassError;
use crate::specialize::FunctionKey;
use crate::typed as t;

/// What each `from_nat` asked so far answered, in one compilation.
pub(crate) struct Narrowings<'a> {
    program: &'a t::Program,
    cx: &'a Context,
    /// Each definition made ready to be asked, and nothing while it is
    /// being made: one that reaches a numeral of its own type asks itself.
    compiled_functions: RefCell<HashMap<FunctionKey, Option<Rc<Narrowing>>>>,
    results: RefCell<HashMap<(FunctionKey, BigUint), Narrowed>>,
}

struct Narrowing {
    evaluator: ConstEvaluator,
    function: FnId,
    constructors: HashMap<CtorId, Symbol>,
}

/// What a `from_nat` answered for a number.
#[derive(Clone, Debug)]
pub(crate) enum Narrowed {
    /// `Ok` with this, written as a literal builds it.
    Value(LiteralExpr),
    /// `Err`, shown as the source would write the answer.
    Rejected(String),
}

impl<'a> Narrowings<'a> {
    pub(crate) fn new(program: &'a t::Program, cx: &'a Context) -> Self {
        Self {
            program,
            cx,
            compiled_functions: RefCell::default(),
            results: RefCell::default(),
        }
    }

    /// What `key`, the `from_nat` that `shown` names, answers for `written`.
    ///
    /// # Errors
    ///
    /// Where the definition cannot be asked here: it reaches a numeral of
    /// its own type, calls outside the program, or takes more work than a
    /// numeral is allowed.
    pub(crate) fn evaluate(
        self: &Rc<Self>,
        key: &FunctionKey,
        shown: &str,
        written: &BigUint,
    ) -> Result<Narrowed, PassError> {
        let cached = (key.clone(), written.clone());
        if let Some(found) = self.results.borrow().get(&cached) {
            return Ok(found.clone());
        }
        let narrowing = self.narrowing(key, shown)?;
        let constant = narrowing
            .evaluator
            .evaluate(narrowing.function, std::slice::from_ref(written))
            .map_err(|error| {
                PassError::from(match error {
                    ConstEvalError::NeedsRuntime => format!(
                        "cannot evaluate `{shown}({written})` at compile time because it needs a runtime value"
                    ),
                    ConstEvalError::Limit(_) => format!(
                        "compile-time evaluation of `{shown}({written})` exceeded its budget"
                    ),
                })
            })?;
        let constant = narrowing.evaluator.view(&constant);
        let ok =
            narrowing.constructors.get(&constant.constructor()) == Some(&self.cx.prelude.result_ok);
        let result = match (ok, constant.view()) {
            (true, ConstantView::Constructor(view)) => {
                let fields = view.fields();
                let [value] = fields.as_slice() else {
                    return Err(PassError::from(
                        "`Ok` must contain exactly one value".to_owned(),
                    ));
                };
                Narrowed::Value(narrowing.literal(*value).ok_or_else(|| {
                    PassError::from(format!(
                        "`{shown}({written})` returns a value the compiler cannot represent as a numeral"
                    ))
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
    ) -> Result<Rc<Narrowing>, PassError> {
        match self.compiled_functions.borrow().get(key) {
            Some(Some(compiled)) => return Ok(Rc::clone(compiled)),
            Some(None) => {
                return Err(PassError::from(format!(
                    "`{shown}` cannot use a numeral of its own type: the compiler runs it to read one"
                )));
            }
            None => {}
        }
        self.compiled_functions
            .borrow_mut()
            .insert(key.clone(), None);
        let compiled = Rc::new(self.compile(key)?);
        self.compiled_functions
            .borrow_mut()
            .insert(key.clone(), Some(Rc::clone(&compiled)));
        Ok(compiled)
    }

    fn compile(self: &Rc<Self>, key: &FunctionKey) -> Result<Narrowing, PassError> {
        let cx = self.cx;
        let to_error =
            |diagnostic: crate::diagnostic::Diagnostic| PassError::from(diagnostic.message);
        let program = crate::specialize::monomorphize_definition(
            self.program,
            cx,
            key.clone(),
            Rc::clone(self),
        )?;
        crate::second_class::check(&program, cx).map_err(to_error)?;
        let program = crate::callbacks::lower(program, cx).map_err(to_error)?;
        let program = crate::pattern_compile::compile(program, cx).map_err(to_error)?;
        let lowered = crate::barb_lower::lower_definition(program, cx)?;
        let evaluator = ConstEvaluator::new(lowered.program)
            .map_err(|error| PassError::from(error.to_string()))?;
        Ok(Narrowing {
            evaluator,
            function: lowered.function,
            constructors: lowered.constructors,
        })
    }
}

impl Narrowing {
    /// The literal building `value`, where it is naturals and declared
    /// constructors all the way down.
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

    /// `value` as the source would write it, as far as it is naturals and
    /// declared constructors.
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
