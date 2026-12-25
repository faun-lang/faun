//! Only the sections this compiler needs are written. A section that would
//! be empty is left out entirely.

use super::{Code, END, F64, FUNC_TYPE, I32, I32_CONST, I64};
use faun_machine::targets::bytes::{Bytes, len32};

/// A module must list its sections in this order.
const TYPE: u8 = 1;
const IMPORT: u8 = 2;
const FUNCTION: u8 = 3;
const MEMORY: u8 = 5;
const GLOBAL: u8 = 6;
const EXPORT: u8 = 7;
const CODE: u8 = 10;
const DATA: u8 = 11;

const KIND_FUNC: u8 = 0x00;
const KIND_MEMORY: u8 = 0x02;
const MUTABLE: u8 = 0x01;

const WASI: &str = "wasi_snapshot_preview1";
const PAGE_SIZE: u32 = 65536;

pub(crate) fn encode(code: &Code) -> Vec<u8> {
    // Imports come first in the function index space, so every body is
    // numbered after them.
    let imports = len32(code.imports.len());
    let mut out = Bytes::default();
    out.bytes(b"\0asm");
    out.bytes(&[1, 0, 0, 0]);

    types(&mut out, code);
    // A section with a count of zero is still a section. So the guard is on
    // the count, not on the bytes it writes.
    if !code.imports.is_empty() {
        out.section(IMPORT, |s| {
            s.uleb(imports);
            for (index, name) in code.imports.iter().enumerate() {
                s.name(WASI);
                s.name(name);
                s.byte(KIND_FUNC);
                s.uleb(len32(index));
            }
        });
    }
    out.section(FUNCTION, |s| {
        s.uleb(len32(code.bodies.len()));
        for index in 0..code.bodies.len() {
            s.uleb(imports + len32(index));
        }
    });
    if code.has_memory {
        out.section(MEMORY, |s| {
            s.uleb(1);
            s.byte(0x00);
            s.uleb(pages(code));
        });
    }
    globals(&mut out, code);
    exports(&mut out, code, imports);
    bodies(&mut out, code);
    data(&mut out, code);

    out.finish()
}

/// Functions of the same shape do not share a type. Nothing yet has enough
/// of them for deduplicating the table to be worth it.
fn types(out: &mut Bytes, code: &Code) {
    out.section(TYPE, |s| {
        s.uleb(len32(code.imports.len() + code.bodies.len()));
        for name in &code.imports {
            let (params, returns): (&[u8], &[u8]) = match *name {
                // fd_write and fd_read: (fd, iovs, iovs_len, transferred)
                // poll_oneoff: (subscriptions, events, count, count happened)
                "fd_write" | "fd_read" | "poll_oneoff" => (&[I32; 4], &[I32]),
                // The same, with the place before the last.
                "fd_pwrite" | "fd_pread" => (&[I32, I32, I32, I64, I32], &[I32]),
                "proc_exit" => (&[I32], &[]), // (status)
                // args_sizes_get and environ_sizes_get: (count, bytes)
                // args_get and environ_get: (addresses, strings)
                // random_get: (buf, buf_len)
                // fd_filestat_get: (fd, filestat)
                "args_sizes_get" | "args_get" | "environ_sizes_get" | "environ_get"
                | "random_get" | "fd_filestat_get" => (&[I32; 2], &[I32]),
                // (dir, lookup flags, path, path_len, open flags, rights,
                // rights inherited, descriptor flags, opened)
                "path_open" => (&[I32, I32, I32, I32, I32, I64, I64, I32, I32], &[I32]),
                // (dir, path, path_len, dir, new path, new path_len)
                "path_rename" => (&[I32; 6], &[I32]),
                "path_unlink_file" => (&[I32; 3], &[I32]), // (dir, path, path_len)
                "fd_close" | "fd_sync" => (&[I32], &[I32]), // (fd)
                "clock_time_get" => (&[I32, I64, I32], &[I32]), // (id, precision, time)
                other => panic!("no signature for `{other}`"),
            };
            signature(s, params, returns);
        }
        for body in &code.bodies {
            signature(s, &body.params, &body.returns);
        }
    });
}

/// The stack pointer of frame slots, where a body has them.
fn globals(out: &mut Bytes, code: &Code) {
    let Some(top) = code.stack_top else {
        return;
    };
    out.section(GLOBAL, |s| {
        s.uleb(1);
        s.byte(I32);
        s.byte(MUTABLE);
        s.byte(I32_CONST);
        s.sleb(top.cast_signed());
        s.byte(END);
    });
}

/// WASI finds these exports by name.
fn exports(out: &mut Bytes, code: &Code, imports: u32) {
    out.section(EXPORT, |s| {
        s.uleb(1 + u32::from(code.has_memory));
        if code.has_memory {
            s.name("memory");
            s.byte(KIND_MEMORY);
            s.uleb(0);
        }
        s.name("_start");
        s.byte(KIND_FUNC);
        s.uleb(imports + len32(code.entry));
    });
}

fn bodies(out: &mut Bytes, code: &Code) {
    out.section(CODE, |s| {
        s.uleb(len32(code.bodies.len()));
        for body in &code.bodies {
            s.sized(|f| {
                let groups = [(body.locals, I32), (body.wides, I64), (body.doubles, F64)];
                let declared = groups.iter().filter(|(count, _)| *count > 0);
                f.uleb(len32(declared.clone().count()));
                for &(count, ty) in declared {
                    f.uleb(count);
                    f.byte(ty);
                }
                f.bytes(&body.code);
                f.byte(END);
            });
        }
    });
}

fn data(out: &mut Bytes, code: &Code) {
    out.section(DATA, |s| {
        if code.data.is_empty() {
            return;
        }
        s.uleb(len32(code.data.len()));
        for segment in &code.data {
            s.uleb(0); // 0 marks an active segment in memory 0.
            s.byte(I32_CONST);
            s.sleb(segment.offset.cast_signed());
            s.byte(END);
            s.uleb(len32(segment.bytes.len()));
            s.bytes(&segment.bytes);
        }
    });
}

fn signature(out: &mut Bytes, params: &[u8], returns: &[u8]) {
    out.byte(FUNC_TYPE);
    out.uleb(len32(params.len()));
    out.bytes(params);
    out.uleb(len32(returns.len()));
    out.bytes(returns);
}

fn pages(code: &Code) -> u32 {
    code.memory_end.div_ceil(PAGE_SIZE).max(1)
}

#[cfg(test)]
mod tests {
    use faun_machine::programs::image;

    use super::*;

    fn hello() -> Vec<u8> {
        image(&crate::Wasm32Wasi, &faun_machine::programs::hello_world())
    }

    #[test]
    fn module_starts_with_magic_and_version() {
        assert_eq!(&hello()[..8], b"\0asm\x01\0\0\0");
    }

    #[test]
    fn sections_are_in_ascending_order() {
        let module = hello();
        let (mut ids, mut at) = (Vec::new(), 8);
        while at < module.len() {
            ids.push(module[at]);
            assert!(
                module[at + 1] < 0x80,
                "section {} is too long to skip",
                ids.len()
            );
            at += 2 + usize::from(module[at + 1]);
        }
        assert_eq!(ids, [TYPE, IMPORT, FUNCTION, MEMORY, EXPORT, CODE, DATA]);
    }

    #[test]
    fn hello_world_fits_in_one_page() {
        assert_eq!(
            pages(&super::super::lower::lower(
                &faun_machine::programs::hello_world()
            )),
            1
        );
    }
}
