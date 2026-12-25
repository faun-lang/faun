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

/// Defines [`Import`] from a line for each function: what this crate calls it,
/// its symbol and the library it is in.
macro_rules! imports {
    ($($name:ident = $symbol:literal in $library:ident,)*) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        pub(crate) enum Import {
            $($name,)*
        }

        impl Import {
            pub(crate) const fn symbol(self) -> &'static str {
                match self {
                    $(Self::$name => $symbol,)*
                }
            }

            pub(crate) const fn library(self) -> Library {
                match self {
                    $(Self::$name => Library::$library,)*
                }
            }
        }
    };
}

imports! {
    Memcpy = "_memcpy" in System,
    Strlen = "_strlen" in System,
    ObjcGetClass = "_objc_getClass" in Objc,
    SelRegisterName = "_sel_registerName" in Objc,
    ObjcMsgSend = "_objc_msgSend" in Objc,
    ObjcAutoreleasePoolPush = "_objc_autoreleasePoolPush" in Objc,
    ObjcAutoreleasePoolPop = "_objc_autoreleasePoolPop" in Objc,
    ObjcRelease = "_objc_release" in Objc,
    CfFileDescriptorCreate = "_CFFileDescriptorCreate" in CoreFoundation,
    CfFileDescriptorCreateRunLoopSource = "_CFFileDescriptorCreateRunLoopSource" in CoreFoundation,
    CfFileDescriptorEnableCallBacks = "_CFFileDescriptorEnableCallBacks" in CoreFoundation,
    CfFileDescriptorDisableCallBacks = "_CFFileDescriptorDisableCallBacks" in CoreFoundation,
    CfFileDescriptorInvalidate = "_CFFileDescriptorInvalidate" in CoreFoundation,
    CfRunLoopGetCurrent = "_CFRunLoopGetCurrent" in CoreFoundation,
    CfRunLoopAddSource = "_CFRunLoopAddSource" in CoreFoundation,
    CgColorSpaceCreateDeviceRgb = "_CGColorSpaceCreateDeviceRGB" in CoreGraphics,
    CgBitmapContextCreate = "_CGBitmapContextCreate" in CoreGraphics,
    CgBitmapContextGetData = "_CGBitmapContextGetData" in CoreGraphics,
    CgBitmapContextCreateImage = "_CGBitmapContextCreateImage" in CoreGraphics,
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
