//! The routines that a target provides to a program, listed in [`Routines`].
//!
//! A target's Faun package declares each routine that a program can call, and
//! [`crate::ir::lower()`] reads the routine's contract from that signature.
//! This module holds the contracts of the routines that the compiler calls
//! itself.

use barb::float::Operation;

pub mod memory;

use crate::ir::Class;

/// A parameter of a routine as source declares it. It can take more than one
/// machine argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parameter {
    Scalar(Class),
    /// A list of numbers, passed as the address of the first and the number of
    /// bytes they take. The list must stay live until the routine returns.
    Bytes,
    /// The byte string that a routine appends to. The routine receives only the
    /// address of the free room after the string. The result is the string
    /// followed by the bytes that the routine wrote.
    Onto,
    /// Several byte strings, passed as the address of an array and the number
    /// of its entries. Each entry is an address and a length, a word each. A
    /// longer list is cut off after the first [`PIECES`].
    Pieces,
}

/// The most byte strings passed to a routine at once. Their array is in the
/// caller's frame, so it has to be small. `writev` accepts at most 1024.
pub const PIECES: u32 = 64;

impl Parameter {
    #[must_use]
    pub fn classes(self) -> Vec<Class> {
        match self {
            Self::Scalar(class) => vec![class],
            Self::Bytes => vec![Class::Address, Class::Word],
            Self::Pieces => vec![Class::Frame(crate::ir::Slot::Borrowed), Class::Word],
            Self::Onto => vec![],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Returns {
    Never,
    Unit,
    Value(Class),
    /// The bytes that the routine wrote, and the number it returned. Its last
    /// parameter is the number of bytes there is room for. The address of the
    /// room is passed just before that.
    Filled(Class),
}

#[derive(Clone, Debug)]
pub struct Routine {
    /// The name of the routine in both the source and the target, including any
    /// `!`.
    pub name: String,
    pub parameters: Vec<Parameter>,
    pub returns: Returns,
}

impl Routine {
    #[must_use]
    pub fn new(name: &str, parameters: &[Parameter], returns: Returns) -> Self {
        Self {
            name: name.to_owned(),
            parameters: parameters.to_vec(),
            returns,
        }
    }

    pub fn declare(&self, program: &mut crate::ir::Program) -> crate::ir::FunctionId {
        let names = vec!["argument"; self.parameters.len()];
        self.declare_named(program, &names)
    }

    #[must_use]
    pub fn parameter_classes(&self) -> Vec<Class> {
        let mut classes: Vec<_> = self
            .parameters
            .iter()
            .copied()
            .flat_map(Parameter::classes)
            .collect();
        if matches!(self.returns, Returns::Filled(_)) {
            classes.insert(classes.len() - 1, Class::Address);
        }
        classes
    }

    /// Returns the class of the register that the routine returns, if any.
    #[must_use]
    pub const fn returned_class(&self) -> Option<Class> {
        match self.returns {
            Returns::Value(class) | Returns::Filled(class) => Some(class),
            Returns::Unit | Returns::Never => None,
        }
    }

    /// Declares the routine in `program` with the parameter names that source
    /// gives it.
    ///
    /// # Panics
    /// If there is not exactly one name for each parameter.
    pub fn declare_named(
        &self,
        program: &mut crate::ir::Program,
        names: &[&str],
    ) -> crate::ir::FunctionId {
        assert_eq!(names.len(), self.parameters.len(), "one name per argument");
        let mut expanded: Vec<String> = Vec::new();
        for (&name, parameter) in names.iter().zip(&self.parameters) {
            match parameter {
                Parameter::Scalar(_) => expanded.push(name.to_owned()),
                Parameter::Bytes => {
                    expanded.extend([format!("{name}.at"), format!("{name}.len")]);
                }
                Parameter::Pieces => {
                    expanded.extend([format!("{name}.at"), format!("{name}.count")]);
                }
                Parameter::Onto => {}
            }
        }
        if matches!(self.returns, Returns::Filled(_)) {
            expanded.insert(expanded.len() - 1, "filled.at".to_owned());
        }
        let parameters: Vec<(&str, Class)> = expanded
            .iter()
            .map(String::as_str)
            .zip(self.parameter_classes())
            .collect();
        let returned = self.returned_class();
        let returns = if self.can_return() {
            crate::ir::Returns::Values(returned.as_slice())
        } else {
            crate::ir::Returns::Never
        };
        program.external_named(&self.name, &parameters, returns)
    }

    #[must_use]
    pub const fn result_class(&self) -> Option<Class> {
        match self.returns {
            Returns::Value(class) => Some(class),
            Returns::Unit | Returns::Never | Returns::Filled(_) => None,
        }
    }

    #[must_use]
    pub const fn can_return(&self) -> bool {
        !matches!(self.returns, Returns::Never)
    }

    /// Returns the bounds that the width of the result gives, if the routine
    /// returns a value.
    #[must_use]
    pub fn bounds(&self) -> Option<barb::Bounds> {
        self.result_class().map(natural_bounds)
    }
}

fn natural_bounds(class: Class) -> barb::Bounds {
    let high = match class {
        Class::Word => Some(u64::MAX),
        bounded @ Class::Bounded(_) => bounded.width().map(|bits| {
            if bits < 64 {
                (1u64 << bits) - 1
            } else {
                u64::MAX
            }
        }),
        // Other classes, and numbers of unknown width, have no useful bound.
        _ => None,
    };
    barb::Bounds { low: 0, high }
}

/// The way that a target computes a recognized `fma`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Fused {
    /// By running the Faun definition.
    #[default]
    Software,
    /// With an instruction that every processor of the target has.
    Native,
    /// With an instruction if the processor has one, and otherwise by running
    /// the definition. The routine [`FMA_AVAILABLE`] says which. Both return
    /// the same bits, so a program can't tell the difference.
    Detected,
}

/// The routine that returns whether the processor has a fused multiply-add. It
/// returns the same answer during the whole run.
pub const FMA_AVAILABLE: &str = "fma_available";

/// The routine that returns whether the processor has carryless products, with
/// which a target selects [`crate::ir::block::BlockKind::Remainder`]. It
/// returns the same answer during the whole run.
pub const CARRYLESS_AVAILABLE: &str = "carryless_available";

/// A computation on binary64 floats, as a routine.
///
/// It is for targets whose words are narrower than 64 bits, so that each float
/// is passed in several words. The target emits the routine's code in place of
/// a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WideFloat {
    Operation(Operation),
    /// Returns true if the first float is at most the second, or if either is
    /// NaN.
    NotAbove,
}

impl WideFloat {
    const BITS: u16 = 64;

    pub const ALL: [Self; 6] = [
        Self::Operation(Operation::Add),
        Self::Operation(Operation::Sub),
        Self::Operation(Operation::Mul),
        Self::Operation(Operation::Div),
        Self::Operation(Operation::Sqrt),
        Self::NotAbove,
    ];

    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Operation(Operation::Add) => "f64.add",
            Self::Operation(Operation::Sub) => "f64.sub",
            Self::Operation(Operation::Mul) => "f64.mul",
            Self::Operation(Operation::Div) => "f64.div",
            Self::Operation(Operation::Sqrt) => "f64.sqrt",
            Self::Operation(Operation::Fma) => "f64.fma",
            Self::Operation(Operation::ProductError) => "f64.product_error",
            Self::Operation(Operation::MulSub) => "f64.mul_sub",
            Self::Operation(Operation::Integral(_)) => "f64.integral",
            Self::NotAbove => "f64.not_above",
        }
    }

    #[must_use]
    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|float| float.name() == name)
    }

    fn routine(self) -> Routine {
        let pattern = Class::fixed(Self::BITS);
        let (arity, returned) = match self {
            Self::Operation(operation) => (operation.arity(), pattern),
            Self::NotAbove => (2, Class::fixed(1)),
        };
        Routine::new(
            self.name(),
            &vec![Parameter::Scalar(pattern); arity],
            Returns::Value(returned),
        )
    }
}

/// The routines that a target provides, and the operations that it has
/// instructions for.
///
/// The compiler assumes that a routine has effects, so it keeps every call. The
/// exceptions are the [`WideFloat`] routines and [`FMA_AVAILABLE`], which
/// lowering marks as free of effects.
#[derive(Clone, Debug)]
pub struct Routines {
    contracts: Vec<Routine>,
    /// The width of a word in bits. See [`Self::with_word`].
    word: u16,
    address: Option<u16>,
    floats: bool,
    fused: Fused,
    counts: barb::Counts,
    truncates: bool,
    integral: bool,
}

/// The width used by tests that have no target.
const DEFAULT_WORD: u16 = 64;

impl Default for Routines {
    fn default() -> Self {
        Self {
            contracts: Vec::new(),
            word: DEFAULT_WORD,
            address: None,
            floats: false,
            fused: Fused::Software,
            counts: barb::Counts::NONE,
            truncates: false,
            integral: false,
        }
    }
}

impl Routines {
    /// Returns the routines that compiled code calls itself, to end the program
    /// and to get and return memory. [`crate::platform::memory`] describes each
    /// memory routine.
    #[must_use]
    pub fn builtin() -> Self {
        let word = Parameter::Scalar(Class::Word);
        let a_word = Returns::Value(Class::Word);
        let an_address = Returns::Value(Class::Address);
        let runs = crate::ir::natural::Run::ALL.map(|run| {
            // Each of these returns the carry from the last digit.
            Routine::new(run.name(), &run.params().map(Parameter::Scalar), a_word)
        });
        let contracts = [
            Routine::new("exit!", &[word], Returns::Never),
            Routine::new("grow", &[word], an_address),
            // Targets that own their memory provide these two instead of
            // `grow`.
            Routine::new("heap_start", &[], an_address),
            Routine::new("heap_bytes", &[], a_word),
        ]
        .into_iter()
        .chain(memory::MemoryRoutine::ALL.map(memory::MemoryRoutine::routine));
        #[cfg(test)]
        let contracts = contracts.into_iter().chain([
            // The programs in unit tests read their input with this.
            Routine::new("read_byte!", &[], Returns::Value(Class::fixed(9))),
        ]);
        Self {
            contracts: contracts.into_iter().chain(runs).collect(),
            word: DEFAULT_WORD,
            address: None,
            floats: false,
            fused: Fused::Software,
            counts: barb::Counts::NONE,
            truncates: false,
            integral: false,
        }
    }

    /// Sets the width of a word, which is also the width of a routine's word
    /// result.
    #[must_use]
    pub fn with_word(mut self, bits: u16) -> Self {
        for routine in &mut self.contracts {
            if routine.returns == Returns::Value(Class::Word) {
                routine.returns = Returns::Value(Class::fixed(bits));
            }
        }
        self.word = bits;
        self
    }

    #[must_use]
    pub const fn word(&self) -> u16 {
        self.word
    }

    /// Sets the width of an address. This limits the length of a list, because
    /// every element takes at least one byte.
    #[must_use]
    pub const fn with_address(mut self, bits: u16) -> Self {
        self.address = Some(bits);
        self
    }

    /// Adds the float routines, for a target with float instructions. These
    /// must round to nearest even and must not trap.
    #[must_use]
    pub fn with_floats(mut self) -> Self {
        self.floats = true;
        self.contracts
            .extend(WideFloat::ALL.map(WideFloat::routine));
        self
    }

    /// Sets how a recognized `fma` runs. If the processor decides, this adds
    /// the routine that asks it.
    #[must_use]
    pub fn with_fused(mut self, fused: Fused) -> Self {
        self.fused = fused;
        if fused == Fused::Detected {
            self.contracts.push(Routine::new(
                FMA_AVAILABLE,
                &[],
                Returns::Value(Class::fixed(1)),
            ));
        }
        self
    }

    /// Sets whether the target has an instruction that truncates a float below
    /// 2^63 to an integer. See [`crate::ir::Op::Truncate`].
    #[must_use]
    pub const fn with_truncation(mut self, truncates: bool) -> Self {
        self.truncates = truncates;
        self
    }

    #[must_use]
    pub const fn truncates(&self) -> bool {
        self.truncates
    }

    /// Sets whether the target has an instruction that rounds a float to an
    /// integer value. Without one, the definition runs.
    #[must_use]
    pub const fn with_integral(mut self, integral: bool) -> Self {
        self.integral = integral;
        self
    }

    #[must_use]
    pub const fn integral(&self) -> bool {
        self.integral
    }

    #[must_use]
    pub const fn fused(&self) -> Fused {
        self.fused
    }

    /// Returns the routine that computes `float`, if a float is wider than a
    /// word.
    #[must_use]
    pub fn wide_float(&self, float: WideFloat) -> Option<&Routine> {
        (self.floats && WideFloat::BITS > self.word)
            .then(|| self.get(float.name()))
            .flatten()
    }

    #[must_use]
    pub const fn floats(&self) -> bool {
        self.floats
    }

    /// Sets the bit counts that the target has instructions for, at every width
    /// up to a word.
    #[must_use]
    pub const fn with_counts(mut self, counts: barb::Counts) -> Self {
        self.counts = counts;
        self
    }

    #[must_use]
    pub const fn counts(&self) -> barb::Counts {
        self.counts
    }

    /// Returns the bounds of any number in a word. A routine that fills bytes
    /// also returns a number, which can stand for an error, and these bounds
    /// include it.
    #[must_use]
    pub fn word_bounds(&self) -> barb::Bounds {
        natural_bounds(Class::fixed(self.word))
    }

    /// Returns the bounds of a list's length. The greatest length is less than
    /// the greatest word, so a length plus one always fits in a word.
    #[must_use]
    pub fn length(&self) -> barb::Bounds {
        barb::Bounds {
            low: 0,
            high: Some(self.longest_list()),
        }
    }

    /// The most elements a list can have: one less than a word holds, and no
    /// more than an address does.
    #[must_use]
    pub fn longest_list(&self) -> u64 {
        let most = |bits: u16| u64::MAX >> (64 - bits.min(64));
        let word = most(self.word) - 1;
        self.address.map_or(word, |bits| word.min(most(bits)))
    }

    #[must_use]
    pub fn get(&self, name: &str) -> Option<&Routine> {
        self.contracts.iter().find(|routine| routine.name == name)
    }

    /// Declares the routine called `name` in `program`.
    ///
    /// # Panics
    /// If the environment has no routine with this name.
    pub fn declare(&self, program: &mut crate::ir::Program, name: &str) -> crate::ir::FunctionId {
        self.get(name)
            .unwrap_or_else(|| panic!("no routine named `{name}`"))
            .declare(program)
    }

    pub fn push(&mut self, routine: Routine) {
        self.contracts.push(routine);
    }
}

#[must_use]
pub fn describe_parameters(parameters: &[Parameter]) -> String {
    if parameters.is_empty() {
        return "nothing".to_owned();
    }
    parameters
        .iter()
        .map(|parameter| match parameter {
            Parameter::Bytes | Parameter::Onto => "a byte string".to_owned(),
            Parameter::Pieces => "a list of byte strings".to_owned(),
            Parameter::Scalar(class) => describe_classes(std::slice::from_ref(class)),
        })
        .collect::<Vec<_>>()
        .join(" and ")
}

#[must_use]
pub fn describe_classes(classes: &[Class]) -> String {
    if classes.is_empty() {
        return "nothing".to_owned();
    }
    classes
        .iter()
        .map(|class| match *class {
            Class::Cell(_) => "an algebraic cell".to_owned(),
            Class::Buffer(_) => "a sequence buffer".to_owned(),
            Class::Natural => "an arbitrary-precision natural".to_owned(),
            Class::Word => "a word".to_owned(),
            Class::Address => "an address".to_owned(),
            Class::Frame(_) => "the address of a frame slot".to_owned(),
            Class::Bounded(_) => class.width().map_or_else(
                || "a number with no greatest".to_owned(),
                |bits| format!("{bits} bits"),
            ),
        })
        .collect::<Vec<_>>()
        .join(" and ")
}
