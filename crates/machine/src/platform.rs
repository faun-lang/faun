//! What a program asks of its target, through [`Routines`].
//!
//! A target's Faun package declares each routine that a program can reach, and
//! [`crate::ir::lower()`] reads its contract off that signature. This module holds
//! the contracts of the routines that the compiler itself calls.

use barb::float::Operation;

pub mod memory;

use crate::ir::Class;

/// One source parameter may require more than one machine argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parameter {
    Scalar(Class),
    /// Pass a list of numbers by the address of its first and how many
    /// bytes they span: its length, for bytes. They must remain live until
    /// the routine returns.
    Bytes,
    /// The bytes a routine that fills some fills after: it is passed only
    /// where its room starts, and returns them followed by what it filled.
    Onto,
    /// Pass several byte strings by the address of an array of address and
    /// length pairs, a word each, and how many pairs it holds: as many as
    /// [`PIECES`] at most, from the first.
    Pieces,
}

/// The most byte strings one routine is passed at once. Their pairs are in
/// the caller's frame, and `writev` takes no more than 1024.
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
    /// The bytes that the routine filled, and the number it returned. Its last
    /// parameter is how many bytes there is room for, which follows their address.
    Filled(Class),
}

#[derive(Clone, Debug)]
pub struct Routine {
    /// The source and the target use the same name, including any `!`.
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

    /// What the target returns in a register.
    #[must_use]
    pub const fn returned_class(&self) -> Option<Class> {
        match self.returns {
            Returns::Value(class) | Returns::Filled(class) => Some(class),
            Returns::Unit | Returns::Never => None,
        }
    }

    /// Retain the source parameter names on the external declaration.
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

    /// The machine width bounds a numeric result.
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
        // Non-numeric or unknown-width values supply no useful bound.
        _ => None,
    };
    barb::Bounds { low: 0, high }
}

/// How a target computes a recognized `fma`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Fused {
    /// The definition runs.
    #[default]
    Software,
    /// The instruction, which every processor of the target has.
    Native,
    /// The instruction where the processor has it, as the routine
    /// [`FMA_AVAILABLE`] answers, and the definition elsewhere. Both return
    /// the same bits, so the choice is not observable.
    Detected,
}

/// The low 64 bits of the product of two 64-bit numbers. A target holding
/// neither in one value is passed each as its words, the lowest first, and
/// returns the product so. See
/// [`Tuning::written_products`](crate::targets::Tuning::written_products).
pub const WIDE_PRODUCT: &str = "wide.product";

/// Whether the processor running the program has a fused multiply-add:
/// the same answer for the whole run.
pub const FMA_AVAILABLE: &str = "fma_available";

/// A binary64 computation as a routine. A target computing floats in a word
/// narrower than the pattern is passed each pattern as words and performs
/// the routine in place of a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WideFloat {
    Operation(Operation),
    /// True when unordered or the first pattern is at most the second.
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

/// External calls remain observable because their effects are opaque.
#[derive(Clone, Debug)]
pub struct Routines {
    contracts: Vec<Routine>,
    /// Word results remain target-independent until the target sets a width.
    word: u16,
    address: Option<u16>,
    floats: bool,
    fused: Fused,
    counts: barb::Counts,
    truncates: bool,
    integral: bool,
}

/// Tests without a target use 64-bit words.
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
    /// The routines that compiled code calls for itself: to end the program, and to
    /// get memory and give it back. [`crate::platform::memory`] says what each
    /// memory routine promises.
    #[must_use]
    pub fn builtin() -> Self {
        let word = Parameter::Scalar(Class::Word);
        let a_word = Returns::Value(Class::Word);
        let an_address = Returns::Value(Class::Address);
        let wide = Parameter::Scalar(Class::fixed(64));
        let runs = crate::ir::natural::Run::ALL.map(|run| {
            // A digit routine returns the carry from its last digit.
            Routine::new(run.name(), &run.params().map(Parameter::Scalar), a_word)
        });
        let contracts = [
            Routine::new("exit!", &[word], Returns::Never),
            Routine::new("grow", &[word], an_address),
            // A target that owns its memory answers these two in its place.
            Routine::new("heap_start", &[], an_address),
            Routine::new("heap_bytes", &[], a_word),
            Routine::new(WIDE_PRODUCT, &[wide; 2], Returns::Value(Class::fixed(64))),
        ]
        .into_iter()
        .chain(memory::MemoryRoutine::ALL.map(memory::MemoryRoutine::routine));
        #[cfg(test)]
        let contracts = contracts.into_iter().chain([
            // The unit tests' programs take their input from this.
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

    /// Set the word width used in the target contract.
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

    /// Every sequence element needs at least one addressable byte.
    #[must_use]
    pub const fn with_address(mut self, bits: u16) -> Self {
        self.address = Some(bits);
        self
    }

    /// Native float operations must round to nearest-even without traps.
    #[must_use]
    pub fn with_floats(mut self) -> Self {
        self.floats = true;
        self.contracts
            .extend(WideFloat::ALL.map(WideFloat::routine));
        self
    }

    /// How a recognized `fma` runs. Where the processor decides, the
    /// routine that asks it is part of the contract.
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

    /// Whether a recognized truncation converts a float below 2^63 with
    /// an instruction; see [`crate::ir::Op::Truncate`].
    #[must_use]
    pub const fn with_truncation(mut self, truncates: bool) -> Self {
        self.truncates = truncates;
        self
    }

    #[must_use]
    pub const fn truncates(&self) -> bool {
        self.truncates
    }

    /// Whether a recognized rounding to an integer value is an
    /// instruction, and its definition runs elsewhere.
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

    /// The routine computing `float` where its patterns are wider than a word.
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

    /// Counts are native at every width up to the machine word.
    #[must_use]
    pub const fn with_counts(mut self, counts: barb::Counts) -> Self {
        self.counts = counts;
        self
    }

    #[must_use]
    pub const fn counts(&self) -> barb::Counts {
        self.counts
    }

    /// This includes encoded errors returned alongside filled bytes.
    #[must_use]
    pub fn word_bounds(&self) -> barb::Bounds {
        natural_bounds(Class::fixed(self.word))
    }

    /// The buffer header leaves room for one more than any valid index.
    #[must_use]
    pub fn length(&self) -> barb::Bounds {
        let word = natural_bounds(Class::fixed(self.word));
        let memory = self
            .address
            .filter(|&bits| bits < 64)
            .map(|bits| (1u64 << bits) - 1);
        barb::Bounds {
            high: word
                .high
                .map(|high| memory.map_or(high - 1, |memory| memory.min(high - 1))),
            ..word
        }
    }

    #[must_use]
    pub fn get(&self, name: &str) -> Option<&Routine> {
        self.contracts.iter().find(|routine| routine.name == name)
    }

    /// Declare a routine with this environment’s contract.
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
