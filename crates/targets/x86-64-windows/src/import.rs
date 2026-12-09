/// A function of Windows that a program calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Import {
    AddVectoredExceptionHandler,
    CloseHandle,
    CreateFileW,
    DuplicateHandle,
    ExitProcess,
    GetCommandLineW,
    GetConsoleOutputCP,
    GetFileSizeEx,
    GetLastError,
    GetStdHandle,
    GetSystemTimePreciseAsFileTime,
    NtCreateFile,
    ProcessPrng,
    QueryPerformanceCounter,
    QueryPerformanceFrequency,
    ReadConsoleW,
    ReadFile,
    SetConsoleOutputCP,
    SetThreadStackGuarantee,
    Sleep,
    TerminateProcess,
    VirtualAlloc,
    WriteFile,
}

impl Import {
    pub(crate) const ALL: [Self; 23] = [
        Self::AddVectoredExceptionHandler,
        Self::CloseHandle,
        Self::CreateFileW,
        Self::DuplicateHandle,
        Self::ExitProcess,
        Self::GetCommandLineW,
        Self::GetConsoleOutputCP,
        Self::GetFileSizeEx,
        Self::GetLastError,
        Self::GetStdHandle,
        Self::GetSystemTimePreciseAsFileTime,
        Self::NtCreateFile,
        Self::ProcessPrng,
        Self::QueryPerformanceCounter,
        Self::QueryPerformanceFrequency,
        Self::ReadConsoleW,
        Self::ReadFile,
        Self::SetConsoleOutputCP,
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

    pub(crate) fn slot(self) -> usize {
        let at = Self::ALL.iter().position(|&import| import == self);
        at.expect("every import is listed") * Self::SLOT_BYTES
    }

    pub(crate) fn name(self) -> String {
        format!("{self:?}")
    }

    pub(crate) const fn library(self) -> &'static str {
        match self {
            Self::NtCreateFile => "ntdll.dll",
            Self::ProcessPrng => "bcryptprimitives.dll",
            _ => "KERNEL32.dll",
        }
    }
}
