//! What a target answers for, said once.
//!
//! A routine describes a chosen environment: what a source program may name,
//! and the machine contract a target supplies. Machine lowering reads these
//! contracts, and target acceptance checks calls against its own set. The
//! frontend reads only their names and which use up what they are handed,
//! which the driver copies into a `faun_frontend::Platform`, so it never
//! depends on this crate.
//! Machine programs keep ordinary external function declarations, not this
//! catalog. barb reads none of it -- an external there is a name with no body,
//! like any other.
//!
//! Saying it once is the point. It was said twice before, in two
//! vocabularies that had to agree and nothing checked, and a third time in
//! each target as a `match` on the name with a signature assumed per arm.
//!
//! What a compiler knows is [`Routines::builtin`], and a set is something a
//! program is read against rather than something the compiler is: a routine
//! a target reaches by name and nothing else -- a symbol in a library, a
//! function another module exports -- is one somebody writes down, and a set
//! that cannot grow is a set nobody can write into.

use crate::ir::Class;

/// What one of a routine's parameters is handed.
///
/// A routine reads machine values, and a source value is not always one of
/// them. A byte string is the case that matters here: a machine reads where
/// it starts and how long it is, which is two values where a program wrote
/// one. Saying that here means lowering reads a contract rather than
/// recognising a name, and a second routine taking a string needs nothing
/// added to the tier below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Parameter {
    /// One value, in the machine's terms.
    Scalar(Class),
    /// A run of bytes known before the program runs, handed over as the
    /// address it starts at and the number of bytes it is.
    StaticBytes,
    /// A byte string of any kind, handed over where it lies: in data where
    /// it is known before the program runs, and otherwise in the buffer
    /// holding it, which lives until the primitive answers.
    Bytes,
    /// A byte string handed over as where its first byte lies alone, for a
    /// primitive that knows how many it reads, as a kernel reads a signal
    /// set of a size it is told apart.
    Address,
}

impl Parameter {
    /// The machine values one source argument becomes, in order. A byte
    /// string becomes two; everything else so far becomes itself.
    #[must_use]
    pub fn classes(self) -> Vec<Class> {
        match self {
            Self::Scalar(class) => vec![class],
            Self::StaticBytes | Self::Bytes => vec![Class::Address, Class::Word],
            Self::Address => vec![Class::Address],
        }
    }

    /// How many machine values one source argument becomes.
    #[must_use]
    pub const fn width(self) -> usize {
        match self {
            Self::Scalar(_) | Self::Address => 1,
            Self::StaticBytes | Self::Bytes => 2,
        }
    }
}

/// A host call's control-flow and result contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Returns {
    Never,
    Unit,
    Value(Class),
    /// A byte string the primitive the routine is built on filled, and what
    /// the primitive answered: the program holds both.
    Filled,
}

/// A routine, as every tier that reads one reads it.
#[derive(Clone)]
pub struct Routine {
    /// The one name it has: what a program writes, and what a target is
    /// asked by. Nothing translates between those, so no two tiers can
    /// disagree about which routine a call meant.
    ///
    /// The `!` in one is this language's, and a target knowing it is the
    /// coupling between a frontend and a target that the host interface
    /// gave up trying to avoid.
    pub name: String,
    /// Whether a program may name it.
    ///
    /// One offered to nothing is a routine a target answers for and no
    /// program may reach: the heap's own hook, or anything a target uses to
    /// build what it offers. The tier below still reaches it, since a
    /// program built rather than written is a program too.
    pub offered: bool,
    /// Whether a program asks it with authority: the first argument a
    /// declaration of it takes is what a program was handed to be allowed
    /// to ask, and nothing of it is read. It orders what a program asks and
    /// says who may; a machine hands nothing for it, and handing it over is
    /// not reading what it carries.
    pub authority: bool,
    /// What it reads and what it leaves.
    ///
    /// One entry per argument a program hands it, which is not always one
    /// machine value: [`Parameter::StaticBytes`] is two. A token carrying
    /// nothing takes no slot here and is still written at the call, so what
    /// this counts is what a machine reads rather than what a source wrote.
    pub parameters: Vec<Parameter>,
    pub returns: Returns,
    /// What lowering builds this from, where it is not a routine a target
    /// answers for itself. A target answers only for primitives, which never
    /// see a program's string.
    pub built: Option<Built>,
    /// Whether it uses up what it is handed first: a resource, such as an
    /// open file, of which nothing may be asked afterwards. A type some
    /// routine uses up is a resource, which a program must use up exactly
    /// once; nothing else says what one is.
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

/// A routine lowering builds on a primitive.
///
/// Each answers what its primitive does, as the primitive answers it: how
/// many bytes a stream moved, or the descriptor a name opened as, or the
/// error it met that far short of the top of a word, which is how a kernel
/// answers `-errno`. Telling which is the program's to do, so nothing is
/// kept between one call and the next. Every argument but a byte string or
/// the count is handed on as it is, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Built {
    /// Hand the primitive a byte string where it lies: where its first byte
    /// is and how many bytes it has, whether it was known before the
    /// program ran or worked out since. What the primitive answers.
    Put(String),
    /// Ask the primitive for up to a count of bytes, the last argument,
    /// into a new byte string's buffer, from its first byte: the string of
    /// as many as came, none where the primitive answered an error, and
    /// what the primitive answered. Every argument before the count, such
    /// as a descriptor, is handed on first, then where the buffer starts,
    /// then the count.
    Read(String),
}

impl Routine {
    /// Copy this environment contract into an ordinary machine declaration.
    /// The machine program retains no catalog; targets check the declaration
    /// against their own contracts before emission.
    pub fn declare(&self, program: &mut crate::ir::Program) -> crate::ir::FunctionId {
        let result_class = self.result_class();
        let returns = if self.can_return() {
            crate::ir::Returns::Values(result_class.as_slice())
        } else {
            crate::ir::Returns::Never
        };
        program.external(&self.name, &self.parameter_classes(), returns)
    }

    /// The machine classes it reads, one argument expanded at a time.
    #[must_use]
    pub fn parameter_classes(&self) -> Vec<Class> {
        self.parameters
            .iter()
            .copied()
            .flat_map(Parameter::classes)
            .collect()
    }

    /// Copy this contract while retaining parameter names from the source
    /// declaration.
    ///
    /// # Panics
    /// If there is not exactly one name for each parameter.
    pub fn declare_named(
        &self,
        program: &mut crate::ir::Program,
        names: &[&str],
    ) -> crate::ir::FunctionId {
        assert_eq!(names.len(), self.parameters.len(), "one name per argument");
        // An argument becoming two machine values needs a name for each. The
        // source wrote one, so the second is derived from it rather than
        // asked for: a name is diagnostic here, not part of the contract.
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

    /// What a program may assume about the number it answers with.
    ///
    /// A target answers in a machine's width, so nothing wider than that
    /// width comes back, and the tier above is entitled to know it: a count
    /// a program adds to is a count it has a bound for. One that answers
    /// nothing, or answers something that is not a number, bounds nothing.
    #[must_use]
    pub fn bounds(&self) -> Option<barb::Bounds> {
        self.result_class().map(natural_bounds)
    }
}

/// A value a target hands the entry when the program starts, by name.
///
/// The target produces it where it starts the program, into the entry's
/// frame, and nothing asks for it again. An entry that never reads one has
/// no parameter for it once lowering drops unused ones, so the target never
/// produces it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Startup {
    pub name: String,
    pub class: Class,
}

impl Startup {
    /// What a program may assume about the number it is handed.
    #[must_use]
    pub fn bounds(&self) -> barb::Bounds {
        natural_bounds(self.class)
    }
}

/// The numbers a machine value of `class` can hold.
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
        // A natural, an address, or a width no machine here has: a number
        // with no bound rather than no number.
        _ => None,
    };
    barb::Bounds { low: 0, high }
}

/// The routines a program is read against.
///
/// Every one of them is observable. A name with no body is something outside
/// answers for, and what it does while answering cannot be seen from here,
/// so a program calling one is a program that may be watched working.
///
/// A source program naming anything outside the set it was read with is not a
/// program any target can be handed, and one naming something in it that
/// its own target does not answer for is refused by the target.
#[derive(Clone, Debug)]
pub struct Routines {
    contracts: Vec<Routine>,
    startup: Vec<Startup>,
    /// How many bits a host word is: 64 until a target says otherwise. A
    /// routine answering a word answers [`Class::Word`] until then, and a
    /// number that wide once a target has said.
    word: u16,
    /// How many bits of address a program's memory lies below, once a
    /// target has said: see [`Self::with_address`].
    address: Option<u16>,
    /// Whether its machine computes IEEE 754 arithmetic itself: see
    /// [`Self::with_floats`].
    floats: bool,
    /// Which counts of a word's bits its machine answers with instructions
    /// of its own: see [`Self::with_counts`].
    counts: barb::Counts,
}

/// How many bits a word holds where nothing says otherwise: every machine
/// the compiler targets says, and a table built without one, as a test's
/// is, is a 64-bit machine's.
const DEFAULT_WORD: u16 = 64;

impl Default for Routines {
    /// No routines, on a machine of 64-bit words.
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
    /// What every compiler knows: the routines a target answers for out of
    /// its own machine, rather than by reaching a name somebody wrote down.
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
        // What a program asks, it asks with the authority it was handed.
        let offered = |name: &str, parameters: &[Parameter], returns| {
            define_routine(name, Access::PublicWithAuthority, parameters, returns, None)
        };
        // What a descriptor names, a program asks of by holding the
        // descriptor, which the routine reads.
        let described = |name: &str, parameters: &[Parameter], returns, built: Built| {
            define_routine(name, Access::Public, parameters, returns, Some(built))
        };
        // A primitive a program's routines are built on is asked with the
        // same authority, though no program names it.
        let primitive = |name: &str, parameters: &[Parameter], returns| {
            define_routine(
                name,
                Access::PrimitiveWithAuthority,
                parameters,
                returns,
                None,
            )
        };
        // What a target uses to build what it offers, nobody asks.
        let hidden = |name: &str, parameters: &[Parameter], returns| {
            define_routine(name, Access::Internal, parameters, returns, None)
        };
        let word = Parameter::Scalar(Class::Word);
        let count = Returns::Value(Class::Word);
        let contracts = vec![
            // What a descriptor names, bytes where they lie, and a name
            // opened as one: standard input, output and error are the first
            // three. How many bytes moved, or the descriptor, or an error.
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
            // A name beneath where the program runs, how it is opened, and
            // who may then read or write what it names, where it is made.
            // A target whose kernel reads names up to a nought byte has its
            // host module end the name with one.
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
            // Up to a count of bytes from the target's cryptographically
            // secure generator, into a new byte string: as many as came, and
            // what the generator answered.
            define_routine(
                "random_fill!",
                Access::PublicWithAuthority,
                &[word],
                Returns::Filled,
                Some(Built::Read("random!".into())),
            ),
            // A clock, by the number the target names it by: its time in
            // nanoseconds, 64 bits wherever a word is narrower, which a
            // machine of 32-bit words answers as two.
            define_routine(
                "clock_now!",
                Access::PublicWithAuthority,
                &[word],
                Returns::Value(Class::fixed(64)),
                None,
            ),
            // Sleep until a clock, by the number the target names it by,
            // reads a time in nanoseconds, handed as `clock_now!` answers
            // one: nought, or the error that woke it sooner, as a kernel
            // answers `-errno`.
            define_routine(
                "clock_sleep!",
                Access::PublicWithAuthority,
                &[word, Parameter::Scalar(Class::fixed(64))],
                count,
                None,
            ),
            offered("exit!", &[word], Returns::Never),
            // Sockets and the poller, as Linux's system calls answer them:
            // a descriptor, nought, or a count, or `-errno`. A socket is
            // opened with the authority to listen; what a descriptor names
            // is asked of by holding the descriptor; a listener, a
            // connection and a poller are each used up by closing them.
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
            // The poller's events, into a new byte string of a count of
            // bytes: as many as came, and what the poller answered.
            described(
                "poller_wait!",
                &[word, word, word],
                Returns::Filled,
                Built::Read("epoll_wait!".into()),
            ),
            // Signals, as the kernel's calls answer them: which are held
            // back from what they would do and how, a set handed where it
            // lies with its size told apart; a descriptor that reads those
            // held back, on Linux; and what one does, on Darwin.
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
            // A connection or a listener handed into a poller's custody:
            // its descriptor, which the poller hands back as a connection
            // or a listener once what it waits for is done. Nothing
            // happens outside the program.
            Routine {
                consumes: true,
                ..define_routine("stream_held!", Access::Public, &[word], count, None)
            },
            Routine {
                consumes: true,
                ..define_routine("listener_held!", Access::Public, &[word], count, None)
            },
            // Bytes where they lie to or from what a descriptor names, and a
            // name opened: how many, or the descriptor, or an error.
            primitive("write_fd!", &[word, Parameter::StaticBytes], count),
            primitive(
                "read_fd!",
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
            primitive("signalfd4!", &[word, Parameter::StaticBytes, word], count),
            primitive(
                "sigaction!",
                &[word, Parameter::Scalar(Class::Address), word],
                count,
            ),
            // One argument, two machine values: a machine reads where a run
            // of bytes starts and how long it is.
            primitive("write!", &[Parameter::StaticBytes], Returns::Unit),
            // One byte from standard input, offset by one so nought can say
            // EOF without losing the byte whose bits are all nought.
            primitive("read_byte!", &[], Returns::Value(Class::fixed(9))),
            // The kernel picks the address, so nothing asking for a page
            // says where.
            hidden("grow", &[word], Returns::Value(Class::Address)),
        ];
        // The loops over a natural's digits a target may run itself, each
        // answering what carries out of its last digit.
        let contracts = contracts
            .into_iter()
            .chain(crate::ir::natural::Run::ALL.map(|run| {
                let parameters = run.params().map(Parameter::Scalar);
                hidden(run.name(), &parameters, count)
            }))
            .collect();
        let startup = vec![
            // How many arguments a program was handed.
            Startup {
                name: "argc".to_owned(),
                class: Class::Word,
            },
            // Where the arguments' addresses lie, one word each, and each
            // argument where its address says, ended by a nought byte.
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

    /// Resolve the finite range of a host word for a particular target.
    /// The range is a host contract, not a bound on the language's Nat type.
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

    /// How many bits a host word is.
    #[must_use]
    pub const fn word(&self) -> u16 {
        self.word
    }

    /// Say that everything a program holds in memory lies below `2^bits`,
    /// as a process's addresses do on its machine: x86-64 Linux gives a
    /// process the low 47 bits of address unless it asks for more, which a
    /// Faun program never does, wasm32's memory is at most 4 GiB, and the
    /// 6502 addresses 64 KiB. Every element of a sequence takes a byte at
    /// least, so this bounds how long a sequence is.
    #[must_use]
    pub const fn with_address(mut self, bits: u16) -> Self {
        self.address = Some(bits);
        self
    }

    /// Say that the machine computes each [`barb::float::Float`] with an
    /// instruction of its own, correctly rounded to nearest-even and never
    /// trapping, so that a definition recognized as one is answered by
    /// the instruction rather than by its body.
    #[must_use]
    pub const fn with_floats(mut self) -> Self {
        self.floats = true;
        self
    }

    /// Whether its machine computes IEEE 754 arithmetic itself.
    #[must_use]
    pub const fn floats(&self) -> bool {
        self.floats
    }

    /// Say that the machine works out each of `counts` of a word's bits
    /// with instructions of its own, at every width up to its word, so that
    /// a definition recognized as one is answered by them rather than by
    /// its body. Barb keeps such a definition whole, and inlines the others.
    #[must_use]
    pub const fn with_counts(mut self, counts: barb::Counts) -> Self {
        self.counts = counts;
        self
    }

    /// Which counts of a word's bits its machine answers itself.
    #[must_use]
    pub const fn counts(&self) -> barb::Counts {
        self.counts
    }

    /// What a machine word holds: any number of its width, which is what a
    /// routine answers beside the bytes it fills, a count or `-errno` far
    /// above any count.
    #[must_use]
    pub fn word_bounds(&self) -> barb::Bounds {
        natural_bounds(Class::fixed(self.word))
    }

    /// What a sequence's length can be. A sequence is held in memory, and
    /// how many elements it has is a word, so no more than a word holds;
    /// and its buffer's header takes memory too, so fewer than that: one
    /// more than an index into it still fits a word. Where a target says
    /// how much memory there is, every element takes a byte of it at least
    /// (a buffer of elements that take none still allocates a byte for
    /// each), so no more elements than bytes: on x86-64 a length times
    /// eight, a count of bits, still fits a word.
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

    /// Every routine it answers for, offered to a program or not.
    pub fn all(&self) -> impl Iterator<Item = &Routine> {
        self.contracts.iter()
    }

    /// Every routine a program may call by name.
    pub fn offered(&self) -> impl Iterator<Item = &Routine> {
        self.contracts.iter().filter(|routine| routine.offered)
    }

    /// The routine a target answers to by `name`.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&Routine> {
        self.contracts.iter().find(|routine| routine.name == name)
    }

    /// The startup value a target hands the entry by `name`.
    #[must_use]
    pub fn startup(&self, name: &str) -> Option<&Startup> {
        self.startup.iter().find(|value| value.name == name)
    }

    /// Declare one of this environment's contracts in a machine program.
    ///
    /// # Panics
    /// If the environment has no routine with this name.
    pub fn declare(&self, program: &mut crate::ir::Program, name: &str) -> crate::ir::FunctionId {
        self.get(name)
            .unwrap_or_else(|| panic!("no routine named `{name}`"))
            .declare(program)
    }

    /// The ones named, and no others. What a target answers for is not what
    /// every target answers for, and a program is read against the one it
    /// is being compiled for.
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

    /// Take one more in, which is how a routine somebody wrote down arrives.
    pub fn push(&mut self, routine: Routine) {
        self.contracts.push(routine);
    }
}

/// A run of arguments as a sentence, for saying what a routine wanted.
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

/// A run of classes as a sentence, for saying what a routine wanted and
/// what it was handed instead.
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
