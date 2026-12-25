/// Defines [`Import`] from a line for each function: its name and the library it
/// is in.
macro_rules! imports {
    ($($name:ident in $library:literal,)*) => {
        /// A function of Windows that a program calls.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum Import {
            $($name,)*
        }

        impl Import {
            pub(crate) const ALL: &[Self] = &[$(Self::$name,)*];

            pub(crate) const fn name(self) -> &'static str {
                match self {
                    $(Self::$name => stringify!($name),)*
                }
            }

            pub(crate) const fn library(self) -> &'static str {
                match self {
                    $(Self::$name => $library,)*
                }
            }
        }
    };
}

imports! {
    AddVectoredExceptionHandler in "KERNEL32.dll",
    CloseHandle in "KERNEL32.dll",
    CreateFileW in "KERNEL32.dll",
    ExitProcess in "KERNEL32.dll",
    FlushFileBuffers in "KERNEL32.dll",
    FreeEnvironmentStringsW in "KERNEL32.dll",
    GetCommandLineW in "KERNEL32.dll",
    GetConsoleOutputCP in "KERNEL32.dll",
    GetEnvironmentStringsW in "KERNEL32.dll",
    GetFileSizeEx in "KERNEL32.dll",
    GetLastError in "KERNEL32.dll",
    GetStdHandle in "KERNEL32.dll",
    GetSystemTimePreciseAsFileTime in "KERNEL32.dll",
    NtCreateFile in "ntdll.dll",
    NtSetInformationFile in "ntdll.dll",
    ProcessPrng in "bcryptprimitives.dll",
    QueryPerformanceCounter in "KERNEL32.dll",
    QueryPerformanceFrequency in "KERNEL32.dll",
    ReadConsoleW in "KERNEL32.dll",
    ReadFile in "KERNEL32.dll",
    SetConsoleOutputCP in "KERNEL32.dll",
    SetFilePointerEx in "KERNEL32.dll",
    SetThreadStackGuarantee in "KERNEL32.dll",
    Sleep in "KERNEL32.dll",
    TerminateProcess in "KERNEL32.dll",
    VirtualAlloc in "KERNEL32.dll",
    WriteFile in "KERNEL32.dll",
}

impl Import {
    /// The loader writes the function's address to the first word. Every
    /// function has an import descriptor and a table of addresses of its own,
    /// so the second word is the zero that ends that table.
    pub(crate) const SLOT_BYTES: usize = 16;
    pub(crate) const SLOTS_BYTES: usize = Self::ALL.len() * Self::SLOT_BYTES;

    /// Returns the offset of the function's address in the table of imports.
    pub(crate) fn slot(self) -> u16 {
        let at = Self::ALL.iter().position(|&import| import == self);
        u16::try_from(at.expect("every import is listed") * Self::SLOT_BYTES)
            .expect("a small table")
    }

    /// Returns the import whose slot contains the offset `slot`.
    pub(crate) fn at(slot: u16) -> Option<Self> {
        Self::ALL.get(usize::from(slot) / Self::SLOT_BYTES).copied()
    }
}
