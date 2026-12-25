//! The functions that the page and the compiler call in each other. Bytes are
//! passed through one buffer, whose address `buffer` returns.

#![expect(
    unsafe_code,
    reason = "only an unsafe attribute names an export or an import"
)]

use std::cell::RefCell;

use faun_driver::Ran;

use crate::Page;

thread_local! {
    static BUFFER: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[link(wasm_import_module = "page")]
unsafe extern "C" {
    /// Returns the exit status, or a negative number if the program was
    /// stopped. If the page collects standard output, it's in the buffer.
    safe fn execute(module: *const u8, length: usize) -> i32;
    safe fn report(text: *const u8, length: usize);
}

/// Makes room for `length` bytes in the buffer and returns its address.
#[unsafe(no_mangle)]
extern "C" fn buffer(length: usize) -> *mut u8 {
    BUFFER.with_borrow_mut(|buffer| {
        buffer.clear();
        buffer.resize(length, 0);
        buffer.as_mut_ptr()
    })
}

/// Runs the program in the buffer.
#[unsafe(no_mangle)]
extern "C" fn run() {
    crate::run(&source(), &mut Browser);
}

/// Runs the expectations of the program in the buffer.
#[unsafe(no_mangle)]
extern "C" fn test() {
    crate::test(&source(), &mut Browser);
}

fn source() -> String {
    std::panic::set_hook(Box::new(|panic| Browser.report(&format!("{panic}\n"))));
    String::from_utf8(BUFFER.take()).expect("the page encodes the text")
}

struct Browser;

impl Page for Browser {
    fn execute(&mut self, module: &[u8]) -> Ran {
        let status = execute(module.as_ptr(), module.len());
        Ran {
            stdout: BUFFER.take(),
            stderr: Vec::new(),
            failed_with: match status {
                0 => None,
                1.. => Some(format!("exit status: {status}")),
                _ => Some("a trap".to_owned()),
            },
        }
    }

    fn report(&mut self, text: &str) {
        report(text.as_ptr(), text.len());
    }
}
