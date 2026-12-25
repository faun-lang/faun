//! The library functions of macOS that a program can call, under the C calling
//! convention. Their addresses are in a table, which dyld fills in when it
//! loads the image.

/// A library that an image can load. Every image loads libSystem, and only the
/// others that it needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Library {
    System,
    Objc,
    CoreFoundation,
    CoreGraphics,
    /// Loaded for its classes, which a program looks up by name. The program
    /// doesn't call its functions directly.
    AppKit,
}

impl Library {
    pub(crate) const fn path(self) -> &'static str {
        match self {
            Self::System => "/usr/lib/libSystem.B.dylib",
            Self::Objc => "/usr/lib/libobjc.A.dylib",
            Self::CoreFoundation => {
                "/System/Library/Frameworks/CoreFoundation.framework/Versions/A/CoreFoundation"
            }
            Self::CoreGraphics => {
                "/System/Library/Frameworks/CoreGraphics.framework/Versions/A/CoreGraphics"
            }
            Self::AppKit => "/System/Library/Frameworks/AppKit.framework/Versions/C/AppKit",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Import {
    Memcpy,
    Strlen,
    ObjcGetClass,
    SelRegisterName,
    ObjcMsgSend,
    ObjcAutoreleasePoolPush,
    ObjcAutoreleasePoolPop,
    ObjcRelease,
    CfFileDescriptorCreate,
    CfFileDescriptorCreateRunLoopSource,
    CfFileDescriptorEnableCallBacks,
    CfFileDescriptorDisableCallBacks,
    CfFileDescriptorInvalidate,
    CfRunLoopGetCurrent,
    CfRunLoopAddSource,
    CgColorSpaceCreateDeviceRgb,
    CgBitmapContextCreate,
    CgBitmapContextGetData,
    CgBitmapContextCreateImage,
}

impl Import {
    pub(crate) const fn symbol(self) -> &'static str {
        match self {
            Self::Memcpy => "_memcpy",
            Self::Strlen => "_strlen",
            Self::ObjcGetClass => "_objc_getClass",
            Self::SelRegisterName => "_sel_registerName",
            Self::ObjcMsgSend => "_objc_msgSend",
            Self::ObjcAutoreleasePoolPush => "_objc_autoreleasePoolPush",
            Self::ObjcAutoreleasePoolPop => "_objc_autoreleasePoolPop",
            Self::ObjcRelease => "_objc_release",
            Self::CfFileDescriptorCreate => "_CFFileDescriptorCreate",
            Self::CfFileDescriptorCreateRunLoopSource => "_CFFileDescriptorCreateRunLoopSource",
            Self::CfFileDescriptorEnableCallBacks => "_CFFileDescriptorEnableCallBacks",
            Self::CfFileDescriptorDisableCallBacks => "_CFFileDescriptorDisableCallBacks",
            Self::CfFileDescriptorInvalidate => "_CFFileDescriptorInvalidate",
            Self::CfRunLoopGetCurrent => "_CFRunLoopGetCurrent",
            Self::CfRunLoopAddSource => "_CFRunLoopAddSource",
            Self::CgColorSpaceCreateDeviceRgb => "_CGColorSpaceCreateDeviceRGB",
            Self::CgBitmapContextCreate => "_CGBitmapContextCreate",
            Self::CgBitmapContextGetData => "_CGBitmapContextGetData",
            Self::CgBitmapContextCreateImage => "_CGBitmapContextCreateImage",
        }
    }

    pub(crate) const fn library(self) -> Library {
        match self {
            Self::Memcpy | Self::Strlen => Library::System,
            Self::ObjcGetClass
            | Self::SelRegisterName
            | Self::ObjcMsgSend
            | Self::ObjcAutoreleasePoolPush
            | Self::ObjcAutoreleasePoolPop
            | Self::ObjcRelease => Library::Objc,
            Self::CfFileDescriptorCreate
            | Self::CfFileDescriptorCreateRunLoopSource
            | Self::CfFileDescriptorEnableCallBacks
            | Self::CfFileDescriptorDisableCallBacks
            | Self::CfFileDescriptorInvalidate
            | Self::CfRunLoopGetCurrent
            | Self::CfRunLoopAddSource => Library::CoreFoundation,
            Self::CgColorSpaceCreateDeviceRgb
            | Self::CgBitmapContextCreate
            | Self::CgBitmapContextGetData
            | Self::CgBitmapContextCreateImage => Library::CoreGraphics,
        }
    }
}

/// The functions that an image imports. Each has a slot in a table of
/// addresses.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Imports {
    /// Sorted, without duplicates. A function's slot is its position here.
    pub(crate) functions: Vec<Import>,
}

impl Imports {
    pub(crate) fn of(called: impl IntoIterator<Item = Import>) -> Self {
        let mut functions: Vec<Import> = called.into_iter().collect();
        functions.sort_unstable();
        functions.dedup();
        Self { functions }
    }

    pub(crate) const fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }

    /// Returns the offset in bytes of `import` in the table of addresses.
    pub(crate) fn slot(&self, import: Import) -> Option<usize> {
        self.functions
            .iter()
            .position(|&called| called == import)
            .map(|at| at * 8)
    }

    /// Returns the libraries that an image loads, with libSystem first.
    ///
    /// A program that uses the Objective-C runtime also needs `AppKit`, because
    /// it looks up `AppKit`'s classes by name.
    pub(crate) fn libraries(&self) -> Vec<Library> {
        let mut libraries: Vec<Library> = self.functions.iter().map(|f| f.library()).collect();
        libraries.push(Library::System);
        if libraries.contains(&Library::Objc) {
            libraries.push(Library::AppKit);
        }
        libraries.sort_unstable();
        libraries.dedup();
        libraries
    }

    /// Returns the number that tells dyld which library `import` is in. It's
    /// the library's position in [`Self::libraries`], counted from one.
    pub(crate) fn ordinal(&self, import: Import) -> u8 {
        let at = self
            .libraries()
            .iter()
            .position(|&library| library == import.library())
            .expect("each import's library is loaded");
        u8::try_from(at + 1).expect("few libraries")
    }
}
