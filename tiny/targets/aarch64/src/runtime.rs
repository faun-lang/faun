//! What compiled code knows about the runtime, which is C in `runtime`.
use faun_tiny::ssa::Host;

/// The runtime for each system.
pub(crate) const LINUX: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/linux.bin"));
pub(crate) const MACOS: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/macos.bin"));

/// Fields of the heap: the number of arguments, how many counted nodes are in
/// use, and the results of constants. Two words for each size of cell in words
/// come before.
pub(crate) const ARGC: i32 = 1 << 13;
pub(crate) const LIVE: i32 = ARGC + 8;
pub(crate) const VIEWS: i32 = ARGC + 16;
pub(crate) const GLOBALS: i32 = 1 << 14;

/// Routines that only this target calls. The table in `runtime.c` has them
/// after those in [`Host`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Own {
    Add,
    Sub,
    NatSub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    /// An order plus one: 0, 1 or 2.
    Compare,
    /// The low 64 bits.
    Word,
    /// A machine word as a natural.
    Nat,
    Double,
    Start,
    Exit,
}

/// Something to call: a function that the compiler has numbered, or a routine
/// from the last numbers that fit a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Callee(pub(crate) usize);

const FIRST: usize = (1 << 26) - 256;

impl Callee {
    /// The place of a routine in the table.
    pub(crate) const fn routine(self) -> Option<usize> {
        self.0.checked_sub(FIRST)
    }
}

impl From<Host> for Callee {
    #[expect(clippy::as_conversions, reason = "the table is in the enum's order")]
    fn from(routine: Host) -> Self {
        Self(FIRST + routine as usize)
    }
}

impl From<Own> for Callee {
    #[expect(clippy::as_conversions, reason = "the table is in the enum's order")]
    fn from(routine: Own) -> Self {
        Self(FIRST + Host::ALL.len() + routine as usize)
    }
}

#[test]
fn table_has_every_routine_in_order() {
    let source = include_str!("../runtime/runtime.c");
    let entries: Vec<_> = source
        .split(['(', ')'])
        .zip(source.split(['(', ')']).skip(1))
        .filter(|(kind, _)| kind.ends_with(" ENTRY") || kind.ends_with(" NONE"))
        .map(|(_, name)| name)
        .filter(|&name| name != "name")
        .collect();
    let snake = |routine: &Host| {
        let mut name = String::new();
        for c in format!("{routine:?}").chars() {
            if c.is_ascii_uppercase() && !name.is_empty() {
                name.push('_');
            }
            name.push(c.to_ascii_lowercase());
        }
        // C has other uses for some of the names.
        match &*name {
            "array" => "new_array".to_owned(),
            _ => name,
        }
    };
    let expected: Vec<_> = Host::ALL.iter().map(snake).collect();
    let (host, own) = entries.split_at(expected.len());
    assert_eq!(host, expected);
    assert_eq!(own.len(), 17, "one for each of `Own`");
}
