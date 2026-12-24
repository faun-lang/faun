/// A function of Windows that a program calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Import {
    AddVectoredExceptionHandler,
    CloseHandle,
    CreateFileW,
    ExitProcess,
    FlushFileBuffers,
    GetCommandLineW,
    GetConsoleOutputCP,
    GetEnvironmentStringsW,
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
    pub(crate) const ALL: [Self; 25] = [
        Self::AddVectoredExceptionHandler,
        Self::CloseHandle,
        Self::CreateFileW,
        Self::ExitProcess,
        Self::FlushFileBuffers,
        Self::GetCommandLineW,
        Self::GetConsoleOutputCP,
        Self::GetEnvironmentStringsW,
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

    /// The loader writes the function's address to the first word. The second
    /// is zero, which ends the table the import is, all by itself.
    pub(crate) const SLOT_BYTES: usize = 16;
    pub(crate) const SLOTS_BYTES: usize = Self::ALL.len() * Self::SLOT_BYTES;

    /// Where its address is in the table of imports.
    pub(crate) fn slot(self) -> u16 {
        let at = Self::ALL.iter().position(|&import| import == self);
        u16::try_from(at.expect("every import is listed") * Self::SLOT_BYTES)
            .expect("a small table")
    }

    /// The import whose address is at `slot`.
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
