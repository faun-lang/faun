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
    /// The first argument grants authority without occupying a machine slot.
    pub authority: bool,
    /// Authority tokens have no parameter entry.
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
            .field("authority", &self.authority)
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
        #[derive(Clone, Copy)]
        enum Access {
            PublicWithAuthority,
            Public,
            PrimitiveWithAuthority,
            Internal,
        }

        let define_routine =
            |name: &str, access, parameters: &[Parameter], returns, built| Routine {
                name: name.to_owned(),
                offered: matches!(access, Access::Public | Access::PublicWithAuthority),
                authority: matches!(
                    access,
                    Access::PublicWithAuthority | Access::PrimitiveWithAuthority
                ),
                parameters: parameters.to_vec(),
                returns,
                built,
                consumes: false,
            };
        let offered = |name: &str, parameters: &[Parameter], returns| {
            define_routine(name, Access::PublicWithAuthority, parameters, returns, None)
        };
        let described = |name: &str, parameters: &[Parameter], returns, built: Built| {
            define_routine(name, Access::Public, parameters, returns, Some(built))
        };
        let primitive = |name: &str, parameters: &[Parameter], returns| {
            define_routine(
                name,
                Access::PrimitiveWithAuthority,
                parameters,
                returns,
                None,
            )
        };
        let hidden = |name: &str, parameters: &[Parameter], returns| {
            define_routine(name, Access::Internal, parameters, returns, None)
        };
        let word = Parameter::Scalar(Class::Word);
        let count = Returns::Value(Class::Word);
        let contracts = vec![
            described(
                "fd_put!",
                &[word, Parameter::Bytes],
                count,
                Built::Put("write_fd!".into()),
            ),
            described(
                "fd_read!",
                &[word, word],
                Returns::Filled,
                Built::Read("read_fd!".into()),
            ),
            described(
                "console_read!",
                &[word, word],
                Returns::Filled,
                Built::Read("read_console!".into()),
            ),
            // Host modules terminate paths with zero where required.
            define_routine(
                "fd_open!",
                Access::PublicWithAuthority,
                &[Parameter::Bytes, word, word],
                count,
                Some(Built::Put("open_at!".into())),
            ),
            Routine {
                consumes: true,
                ..define_routine("fd_close!", Access::Public, &[word], count, None)
            },
            define_routine(
                "random_fill!",
                Access::PublicWithAuthority,
                &[word],
                Returns::Filled,
                Some(Built::Read("random!".into())),
            ),
            // Windows passes every argument in one string of UTF-16.
            define_routine(
                "command_line",
                Access::Public,
                &[word],
                Returns::Filled,
                Some(Built::Read("command_line!".into())),
            ),
            // Nanoseconds stay 64-bit on targets with narrower words.
            define_routine(
                "clock_now!",
                Access::PublicWithAuthority,
                &[word],
                Returns::Value(Class::fixed(64)),
                None,
            ),
            // Sleep uses the same nanosecond representation as `clock_now!`.
            define_routine(
                "clock_sleep!",
                Access::PublicWithAuthority,
                &[word, Parameter::Scalar(Class::fixed(64))],
                count,
                None,
            ),
            offered("exit!", &[word], Returns::Never),
            define_routine(
                "stop",
                Access::Public,
                &[Parameter::Bytes],
                Returns::Never,
                Some(Built::Stop("write_fd!".into())),
            ),
            offered("socket_open!", &[word, word, word], count),
            define_routine("socket_listen!", Access::Public, &[word, word], count, None),
            define_routine(
                "socket_accept!",
                Access::Public,
                &[word, word, word, word],
                count,
                None,
            ),
            define_routine(
                "fd_control!",
                Access::Public,
                &[word, word, word],
                count,
                None,
            ),
            described(
                "socket_option!",
                &[word, word, word, Parameter::Bytes],
                count,
                Built::Put("setsockopt!".into()),
            ),
            described(
                "socket_bind!",
                &[word, Parameter::Bytes],
                count,
                Built::Put("bind!".into()),
            ),
            described(
                "socket_send!",
                &[word, Parameter::Bytes, word, word, word],
                count,
                Built::Put("sendto!".into()),
            ),
            offered("poller_open!", &[word], count),
            described(
                "poller_control!",
                &[word, word, word, Parameter::Bytes],
                count,
                Built::Put("epoll_ctl!".into()),
            ),
            described(
                "poller_wait!",
                &[word, word, word],
                Returns::Filled,
                Built::Read("epoll_wait!".into()),
            ),
            // The kernel receives the signal set and its size separately.
            described(
                "signal_mask!",
                &[word, Parameter::Address, word, word],
                count,
                Built::Put("rt_sigprocmask!".into()),
            ),
            described(
                "signal_fd!",
                &[word, Parameter::Bytes, word],
                count,
                Built::Put("signalfd4!".into()),
            ),
            described(
                "signal_action!",
                &[word, Parameter::Address, word],
                count,
                Built::Put("sigaction!".into()),
            ),
            Routine {
                consumes: true,
                ..define_routine("socket_close!", Access::Public, &[word], count, None)
            },
            Routine {
                consumes: true,
                ..define_routine("listener_close!", Access::Public, &[word], count, None)
            },
            Routine {
                consumes: true,
                ..define_routine("poller_close!", Access::Public, &[word], count, None)
            },
            // Poller custody transfers ownership without an external effect.
            Routine {
                consumes: true,
                ..define_routine("stream_held!", Access::Public, &[word], count, None)
            },
            Routine {
                consumes: true,
                ..define_routine("listener_held!", Access::Public, &[word], count, None)
            },
            primitive("write_fd!", &[word, Parameter::StaticBytes], count),
            primitive(
                "read_fd!",
                &[word, Parameter::Scalar(Class::Address), word],
                count,
            ),
            primitive(
                "read_console!",
                &[word, Parameter::Scalar(Class::Address), word],
                count,
            ),
            primitive("open_at!", &[Parameter::StaticBytes, word, word], count),
            primitive(
                "setsockopt!",
                &[word, word, word, Parameter::StaticBytes],
                count,
            ),
            primitive("bind!", &[word, Parameter::StaticBytes], count),
            primitive(
                "sendto!",
                &[word, Parameter::StaticBytes, word, word, word],
                count,
            ),
            primitive(
                "epoll_ctl!",
                &[word, word, word, Parameter::StaticBytes],
                count,
            ),
            primitive(
                "epoll_wait!",
                &[word, word, Parameter::Scalar(Class::Address), word],
                count,
            ),
            primitive("random!", &[Parameter::Scalar(Class::Address), word], count),
            primitive(
                "rt_sigprocmask!",
                &[word, Parameter::Scalar(Class::Address), word, word],
                count,
            ),
            primitive(
                "command_line!",
                &[Parameter::Scalar(Class::Address), word],
                count,
            ),
            primitive(
                "rt_sigprocmask!",
                &[word, Parameter::Scalar(Class::Address), word, word],
                count,
            ),
            primitive("signalfd4!", &[word, Parameter::StaticBytes, word], count),
            primitive(
                "sigaction!",
                &[word, Parameter::Scalar(Class::Address), word],
                count,
            ),
            primitive("write!", &[Parameter::StaticBytes], Returns::Unit),
            // Add one to every byte so zero can represent EOF.
            primitive("read_byte!", &[], Returns::Value(Class::fixed(9))),
            hidden("grow", &[word], Returns::Value(Class::Address)),
            // A target that owns its memory answers these two in its place.
            hidden("heap_start", &[], Returns::Value(Class::Address)),
            hidden("heap_bytes", &[], Returns::Value(Class::Word)),
        ];
        // Digit routines return the carry from their last digit.
        let contracts = contracts
            .into_iter()
            .chain(crate::ir::natural::Run::ALL.map(|run| {
                let parameters = run.params().map(Parameter::Scalar);
                hidden(run.name(), &parameters, count)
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
