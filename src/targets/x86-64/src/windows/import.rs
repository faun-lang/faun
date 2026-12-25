/// A function in one of Windows's libraries that a program can call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Import {
    AddVectoredExceptionHandler,
    CloseHandle,
    CreateFileW,
    ExitProcess,
    GetCommandLineW,
    GetConsoleOutputCP,
    GetFileSizeEx,
    GetLastError,
    GetStdHandle,
    GetSystemTimePreciseAsFileTime,
    NtCreateFile,
    NtSetInformationFile,
    ProcessPrng,
    QueryPerformanceCounter,
    QueryPerformanceFrequency,
    ReadConsoleW,
    ReadFile,
    SetConsoleOutputCP,
    SetFilePointerEx,
    SetThreadStackGuarantee,
    Sleep,
    TerminateProcess,
    VirtualAlloc,
    WriteFile,
}

impl Import {
    pub(crate) const ALL: [Self; 24] = [
        Self::AddVectoredExceptionHandler,
        Self::CloseHandle,
        Self::CreateFileW,
        Self::ExitProcess,
        Self::GetCommandLineW,
        Self::GetConsoleOutputCP,
        Self::GetFileSizeEx,
        Self::GetLastError,
        Self::GetStdHandle,
        Self::GetSystemTimePreciseAsFileTime,
        Self::NtCreateFile,
        Self::NtSetInformationFile,
        Self::ProcessPrng,
        Self::QueryPerformanceCounter,
        Self::QueryPerformanceFrequency,
        Self::ReadConsoleW,
        Self::ReadFile,
        Self::SetConsoleOutputCP,
        Self::SetFilePointerEx,
        Self::SetThreadStackGuarantee,
        Self::Sleep,
        Self::TerminateProcess,
        Self::VirtualAlloc,
        Self::WriteFile,
    ];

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

    pub(crate) fn name(self) -> String {
        format!("{self:?}")
    }

    pub(crate) const fn library(self) -> &'static str {
        match self {
            Self::NtCreateFile | Self::NtSetInformationFile => "ntdll.dll",
            Self::ProcessPrng => "bcryptprimitives.dll",
            _ => "KERNEL32.dll",
        }
    }
}
