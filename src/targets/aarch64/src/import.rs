//! The functions of macOS's libraries that a program calls, under the C
//! convention, through a table of addresses that dyld binds as it loads
//! the image.

/// A library an image loads, after libSystem, which every image loads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Library {
    System,
    Objc,
    CoreFoundation,
    CoreGraphics,
    /// Loaded for its classes, which a program finds by name, and never
    /// called directly.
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

/// What an image imports: the functions its code calls, each with a slot
/// in a table of addresses, and the libraries they are in.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Imports {
    /// In the order of their slots.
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

    /// Where the address of `import` is in the table, in bytes.
    pub(crate) fn slot(&self, import: Import) -> Option<usize> {
        self.functions
            .iter()
            .position(|&called| called == import)
            .map(|at| at * 8)
    }

    /// The libraries an image loads, libSystem first. A program that sends
    /// a message finds `AppKit`'s classes by name, so it loads `AppKit`.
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

    /// The library ordinal dyld binds `import` from: its place among
    /// [`Self::libraries`], from one.
    pub(crate) fn ordinal(&self, import: Import) -> u8 {
        let at = self
            .libraries()
            .iter()
            .position(|&library| library == import.library())
            .expect("each import's library is loaded");
        u8::try_from(at + 1).expect("few libraries")
    }
}
