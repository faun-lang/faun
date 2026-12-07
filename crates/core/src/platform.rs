//! Define host routine contracts through [`Routines`].
//!
//! The driver copies names and resource consumption into the frontend.
//! Machine IR stores external declarations, which targets check against
//! their contracts before emission.

use crate::ir::Class;

/// One source parameter may require more than one machine argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parameter {
    Scalar(Class),
    /// Pass immutable bytes by address and length.
    StaticBytes,
    /// The buffer must remain live until the primitive returns.
    Bytes,
    /// Use only an address when the primitive obtains its length separately.
    Address,
}

impl Parameter {
    #[must_use]
    pub fn classes(self) -> Vec<Class> {
        match self {
            Self::Scalar(class) => vec![class],
            Self::StaticBytes | Self::Bytes => vec![Class::Address, Class::Word],
            Self::Address => vec![Class::Address],
        }
    }

    #[must_use]
    pub const fn width(self) -> usize {
        match self {
            Self::Scalar(_) | Self::Address => 1,
            Self::StaticBytes | Self::Bytes => 2,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Returns {
    Never,
    Unit,
    Value(Class),
    /// The filled byte string and the primitive’s result.
    Filled,
}

#[derive(Clone)]
pub struct Routine {
    /// The source and the target use the same name, including any `!`.
    pub name: String,
    /// A private target primitive is unavailable to source programs.
    pub offered: bool,
    pub parameters: Vec<Parameter>,
    pub returns: Returns,
    /// Only primitives are provided directly by the target.
    pub built: Option<Built>,
    /// The consumed first argument must be a resource used exactly once.
    pub consumes: bool,
}

impl std::fmt::Debug for Routine {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Routine")
            .field("name", &self.name)
            .field("offered", &self.offered)
            .field("takes", &self.parameters)
            .field("returns", &self.returns)
            .field("built", &self.built)
            .field("consumes", &self.consumes)
            .finish()
    }
}

/// Wrappers forward raw results, including kernel errors encoded as `-errno`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Built {
    /// Pass the byte string by address and length without copying it.
    Put(String),
    /// Return the bytes read and the raw result, with no bytes on error.
    Read(String),
    /// End the program after writing the byte string to standard error, as a
    /// failed allocation ends it: for what a pure routine cannot answer.
    Stop(String),
}

impl Routine {
    pub fn declare(&self, program: &mut crate::ir::Program) -> crate::ir::FunctionId {
        let result_class = self.result_class();
        let returns = if self.can_return() {
            crate::ir::Returns::Values(result_class.as_slice())
        } else {
            crate::ir::Returns::Never
        };
        program.external(&self.name, &self.parameter_classes(), returns)
    }

    #[must_use]
    pub fn parameter_classes(&self) -> Vec<Class> {
        self.parameters
            .iter()
            .copied()
            .flat_map(Parameter::classes)
            .collect()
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
        // ABI expansion derives extra names for diagnostics only.
        let mut owned: Vec<(String, Class)> = Vec::with_capacity(self.parameters.len());
        for (&name, parameter) in names.iter().zip(&self.parameters) {
            match parameter {
                Parameter::Scalar(class) => owned.push((name.to_owned(), *class)),
                Parameter::StaticBytes | Parameter::Bytes => {
                    owned.push((format!("{name}.at"), Class::Address));
                    owned.push((format!("{name}.len"), Class::Word));
                }
                Parameter::Address => owned.push((format!("{name}.at"), Class::Address)),
            }
        }
        let params: Vec<(&str, Class)> = owned
            .iter()
            .map(|(name, class)| (name.as_str(), *class))
            .collect();
        let result_class = self.result_class();
        let returns = if self.can_return() {
            crate::ir::Returns::Values(result_class.as_slice())
        } else {
            crate::ir::Returns::Never
        };
        program.external_named(&self.name, &params, returns)
    }

    #[must_use]
    pub const fn result_class(&self) -> Option<Class> {
        match self.returns {
            Returns::Value(class) => Some(class),
            Returns::Unit | Returns::Never | Returns::Filled => None,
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

/// Targets produce startup values only for retained entry parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Startup {
    pub name: String,
    pub class: Class,
}

impl Startup {
    #[must_use]
    pub fn bounds(&self) -> barb::Bounds {
        natural_bounds(self.class)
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

/// External calls remain observable because their effects are opaque.
#[derive(Clone, Debug)]
pub struct Routines {
    contracts: Vec<Routine>,
    startup: Vec<Startup>,
    /// Word results remain target-independent until the target sets a width.
    word: u16,
    address: Option<u16>,
    floats: bool,
    counts: barb::Counts,
}

/// Tests without a target use 64-bit words.
const DEFAULT_WORD: u16 = 64;

impl Default for Routines {
    fn default() -> Self {
        Self {
            contracts: Vec::new(),
            startup: Vec::new(),
            word: DEFAULT_WORD,
            address: None,
            floats: false,
            counts: barb::Counts::NONE,
        }
    }
}

impl Routines {
    /// Built-in contracts describe routines provided by the target itself.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "one contract per line, in the order a reader looks for them"
    )]
    pub fn builtin() -> Self {
        let define = |name: &str, offered, parameters: &[Parameter], returns, built| Routine {
            name: name.to_owned(),
            offered,
            parameters: parameters.to_vec(),
            returns,
            built,
            consumes: false,
        };
        let offered = |name: &str, parameters: &[Parameter], returns| {
            define(name, true, parameters, returns, None)
        };
        let described = |name: &str, parameters: &[Parameter], returns, built: Built| {
            define(name, true, parameters, returns, Some(built))
        };
        let primitive = |name: &str, parameters: &[Parameter], returns| {
            define(name, false, parameters, returns, None)
        };
        let word = Parameter::Scalar(Class::Word);
        let address = Parameter::Scalar(Class::Address);
        let nanoseconds = Class::fixed(64);
        let bytes = Parameter::Bytes;
        let fixed_bytes = Parameter::StaticBytes;
        let count = Returns::Value(Class::Word);
        let filled = Returns::Filled;
        let put = |primitive: &str| Built::Put(primitive.into());
        let read = |primitive: &str| Built::Read(primitive.into());
        let contracts = vec![
            described("read!", &[word, word], filled, read("read_fd!")),
            described("write!", &[word, bytes], count, put("write_fd!")),
            Routine {
                consumes: true,
                ..offered("close!", &[word], count)
            },
            // System modules terminate paths with zero where required.
            described("open!", &[bytes, word, word], count, put("open_at!")),
            offered("exit!", &[word], Returns::Never),
            described(
                "stop",
                &[bytes],
                Returns::Never,
                Built::Stop("write_fd!".into()),
            ),
            described("random!", &[word], filled, read("getrandom!")),
            // Nanoseconds stay 64-bit on targets with narrower words.
            offered("clock!", &[word], Returns::Value(nanoseconds)),
            offered("sleep!", &[word, Parameter::Scalar(nanoseconds)], count),
            // Windows passes every argument in one string of UTF-16.
            described("command_line", &[word], filled, read("command_line!")),
            described(
                "read_console!",
                &[word, word],
                filled,
                read("console_read!"),
            ),
            offered("socket!", &[word, word, word], count),
            offered("listen!", &[word, word], count),
            offered("accept_from!", &[word, word, word, word], count),
            offered("control!", &[word, word, word], count),
            described(
                "option!",
                &[word, word, word, bytes],
                count,
                put("setsockopt!"),
            ),
            described("bind!", &[word, bytes], count, put("bind_at!")),
            offered("poller!", &[word], count),
            described(
                "watch!",
                &[word, word, word, bytes],
                count,
                put("epoll_ctl!"),
            ),
            described("events!", &[word, word, word], filled, read("epoll_wait!")),
            // The kernel receives the signal set and its size separately.
            described(
                "signal_mask!",
                &[word, Parameter::Address, word, word],
                count,
                put("rt_sigprocmask!"),
            ),
            described("signal_fd!", &[word, bytes, word], count, put("signalfd4!")),
            described(
                "signal_action!",
                &[word, Parameter::Address, word],
                count,
                put("sigaction!"),
            ),
            primitive("write_fd!", &[word, fixed_bytes], count),
            primitive("read_fd!", &[word, address, word], count),
            primitive("console_read!", &[word, address, word], count),
            primitive("open_at!", &[fixed_bytes, word, word], count),
            primitive("setsockopt!", &[word, word, word, fixed_bytes], count),
            primitive("bind_at!", &[word, fixed_bytes], count),
            primitive("epoll_ctl!", &[word, word, word, fixed_bytes], count),
            primitive("epoll_wait!", &[word, word, address, word], count),
            primitive("getrandom!", &[address, word], count),
            primitive("command_line!", &[address, word], count),
            primitive("rt_sigprocmask!", &[word, address, word, word], count),
            primitive("signalfd4!", &[word, fixed_bytes, word], count),
            primitive("sigaction!", &[word, address, word], count),
            primitive("write_out!", &[fixed_bytes], Returns::Unit),
            // Add one to every byte so zero can represent EOF.
            primitive("read_byte!", &[], Returns::Value(Class::fixed(9))),
            primitive("grow", &[word], Returns::Value(Class::Address)),
            // A target that owns its memory answers these two in its place.
            primitive("heap_start", &[], Returns::Value(Class::Address)),
            primitive("heap_bytes", &[], Returns::Value(Class::Word)),
        ];
        // Digit routines return the carry from their last digit.
        let contracts = contracts
            .into_iter()
            .chain(crate::ir::natural::Run::ALL.map(|run| {
                let parameters = run.params().map(Parameter::Scalar);
                primitive(run.name(), &parameters, count)
            }))
            .collect();
        let startup = vec![
            Startup {
                name: "argc".to_owned(),
                class: Class::Word,
            },
            // Each argument is zero-terminated and has one word of address.
            Startup {
                name: "argv".to_owned(),
                class: Class::Address,
            },
        ];
        Self {
            contracts,
            startup,
            word: DEFAULT_WORD,
            address: None,
            floats: false,
            counts: barb::Counts::NONE,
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
        for value in &mut self.startup {
            if value.class == Class::Word {
                value.class = Class::fixed(bits);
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
    pub const fn with_floats(mut self) -> Self {
        self.floats = true;
        self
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

    /// Includes routines reserved for the target.
    pub fn all(&self) -> impl Iterator<Item = &Routine> {
        self.contracts.iter()
    }

    pub fn offered(&self) -> impl Iterator<Item = &Routine> {
        self.contracts.iter().filter(|routine| routine.offered)
    }

    #[must_use]
    pub fn get(&self, name: &str) -> Option<&Routine> {
        self.contracts.iter().find(|routine| routine.name == name)
    }

    #[must_use]
    pub fn startup(&self, name: &str) -> Option<&Startup> {
        self.startup.iter().find(|value| value.name == name)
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

    #[must_use]
    pub fn only(&self, names: &[&str]) -> Self {
        Self {
            contracts: self
                .contracts
                .iter()
                .filter(|routine| names.contains(&routine.name.as_str()))
                .cloned()
                .collect(),
            startup: self
                .startup
                .iter()
                .filter(|value| names.contains(&value.name.as_str()))
                .cloned()
                .collect(),
            word: self.word,
            address: self.address,
            floats: self.floats,
            counts: self.counts,
        }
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
            Parameter::StaticBytes | Parameter::Bytes | Parameter::Address => {
                "a byte string".to_owned()
            }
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
            Class::Cell => "an algebraic cell".to_owned(),
            Class::Buffer => "a sequence buffer".to_owned(),
            Class::Natural => "an arbitrary-precision natural".to_owned(),
            Class::Word => "a word".to_owned(),
            Class::Address => "an address".to_owned(),
            Class::Bounded(_) => class.width().map_or_else(
                || "a number with no greatest".to_owned(),
                |bits| format!("{bits} bits"),
            ),
        })
        .collect::<Vec<_>>()
        .join(" and ")
}
