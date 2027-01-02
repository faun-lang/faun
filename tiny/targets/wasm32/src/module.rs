//! Put the functions, the helpers that they need and the data into one module.
use crate::emit::{Code, Function};
use crate::encode::{
    Body, CALL, CONST, CONST_32, DROP, END, EQUAL, I32, I64, IF, LOAD, RETURN, UNREACHABLE, signed,
    unsigned, width,
};
use crate::helpers::{FIRST_IMPORT, Helper, IMPORTS, arity};
use crate::runtime::Callee;
use faun_tiny::ssa::{Host, narrow, wide};
use std::ops::Range;

/// The memory starts with the state of the heap. The stack follows, and grows down to this
/// address. Then comes the data.
pub(crate) const STACK_END: i64 = 0x11_0000;
pub(crate) const DATA: i64 = STACK_END + 0x10_0000;
const PAGE: usize = 0x1_0000;

/// Where the words of a system call are.
const SYSTEM_WORDS: i32 = 2048;

/// The functions of the module, in order, and the types that they share.
#[derive(Default)]
struct Module {
    /// Helpers with an import, then all helpers, and the numbers of both.
    imports: Vec<usize>,
    helpers: Vec<usize>,
    import_numbers: [u32; 32],
    helper_numbers: Vec<u32>,
    /// The number of the first function of the program.
    first: u32,
    numbers: Vec<u32>,
    types: Vec<u8>,
    /// Where each type is in `types`.
    places: Vec<Range<usize>>,
}

impl Module {
    fn ty(&mut self, params: impl ExactSizeIterator<Item = u8>, results: &[u8], count: u32) -> u32 {
        let start = self.types.len();
        self.types.push(0x60);
        unsigned(&mut self.types, narrow(params.len()));
        self.types.extend(params);
        unsigned(&mut self.types, count);
        (0..count).for_each(|_| self.types.extend(results));
        let new = &self.types[start..];
        let same = |place: &Range<usize>| self.types[place.clone()] == *new;
        if let Some(i) = self.places.iter().position(same) {
            self.types.truncate(start);
            return narrow(i);
        }
        self.places.push(start..self.types.len());
        narrow(self.places.len() - 1)
    }

    /// Add a helper and those that it calls.
    fn need(&mut self, helpers: &[Helper], system: u32, id: usize) {
        if id > usize::from(FIRST_IMPORT) {
            return self.imports.push(id - usize::from(FIRST_IMPORT));
        }
        if self.helper_numbers[id] != 0 {
            return;
        }
        self.helper_numbers[id] = 1;
        self.helpers.push(id);
        for &(_, id) in helpers[id].calls {
            self.need(helpers, system, id.into());
        }
        if id == 0 {
            for id in (1..32).filter(|&id| system >> id & 1 != 0) {
                self.need(helpers, system, id);
            }
        }
    }

    fn number(&mut self, order: &[faun_tiny::FunId], functions: usize) {
        self.imports.sort_unstable();
        for (i, &id) in self.imports.iter().enumerate() {
            self.import_numbers[id] = narrow(i);
        }
        let first = self.imports.len();
        for (i, &id) in self.helpers.iter().enumerate() {
            self.helper_numbers[id] = narrow(first + i);
        }
        self.first = narrow(first + self.helpers.len());
        self.numbers.resize(functions, 0);
        for (i, id) in (self.first..).zip(order) {
            self.numbers[id.index()] = i;
        }
    }

    fn find(&self, callee: Callee) -> u32 {
        callee.routine().map_or_else(
            || self.numbers[callee.0],
            |id| {
                id.checked_sub(usize::from(FIRST_IMPORT))
                    .map_or_else(|| self.helper_numbers[id], |id| self.import_numbers[id])
            },
        )
    }

    /// Write a function, with the numbers that its calls lack. Their places count from
    /// `start`.
    fn write(
        &self,
        out: &mut Vec<u8>,
        locals: &[u8],
        code: &[u8],
        calls: impl Iterator<Item = (usize, Callee)> + Clone,
    ) {
        let locals = locals.chunk_by(|a, b| a == b);
        let count = narrow(locals.clone().count());
        let sizes = locals.clone().map(|run| width(narrow(run.len())) + 1);
        let numbers = calls.clone().map(|(_, callee)| width(self.find(callee)));
        let size = width(count) + sizes.sum::<u32>() + numbers.sum::<u32>();
        unsigned(out, size + narrow(code.len()) + 1);
        unsigned(out, count);
        for run in locals {
            unsigned(out, narrow(run.len()));
            out.push(run[0]);
        }
        let mut done = 0;
        for (at, callee) in calls {
            out.extend(&code[done..at]);
            unsigned(out, self.find(callee));
            done = at;
        }
        out.extend(&code[done..]);
        out.push(END);
    }
}

/// Add a section, whose size comes before it.
fn section(out: &mut Vec<u8>, id: u8, content: &[u8]) {
    out.push(id);
    unsigned(out, narrow(content.len()));
    out.extend(content);
}

fn name(out: &mut Vec<u8>, name: &str) {
    unsigned(out, narrow(name.len()));
    out.extend(name.bytes());
}

impl Code {
    pub(crate) fn link(&mut self) -> &[u8] {
        let start = self.start();
        let mut module = Module {
            helper_numbers: vec![0; self.helpers.len()],
            ..Module::default()
        };
        for (_, callee) in start.calls.iter().chain(&self.body.calls) {
            if let Some(id) = callee.routine() {
                module.need(self.helpers, self.system, id);
            }
        }
        module.number(&self.order, self.functions.len());
        let signatures = self.signatures(&mut module);
        let mut image = std::mem::take(&mut self.image);
        image.extend(b"\0asm\x01\0\0\0");
        let mut types = Vec::new();
        unsigned(&mut types, narrow(module.places.len()));
        types.extend(&module.types);
        section(&mut image, 1, &types);
        section(&mut image, 2, &signatures[0]);
        section(&mut image, 3, &signatures[1]);
        self.write_memory(&mut image);
        let mut exports = vec![2];
        name(&mut exports, "memory");
        exports.extend([2, 0]);
        name(&mut exports, "_start");
        exports.push(0);
        unsigned(&mut exports, module.first + narrow(self.order.len()));
        section(&mut image, 7, &exports);
        section(&mut image, 10, &self.code(&module, &start));
        self.write_data(&mut image);
        self.image = image;
        &self.image
    }

    /// Run the constants, then `main!`. A constant arrives after those that it reads.
    fn start(&self) -> Body {
        let mut body = Body::default();
        for id in &self.constants {
            body.call(CALL, Callee(id.index()));
            body.call(CALL, Host::Freeze.into());
            body.op(DROP);
        }
        body.call(CALL, Callee(0));
        (0..self.functions[0].results).for_each(|_| body.op(DROP));
        body
    }

    /// The import and the function sections, which fill the one with the types.
    fn signatures(&self, module: &mut Module) -> [Vec<u8>; 2] {
        let (mut imports, mut functions) = (Vec::new(), Vec::new());
        unsigned(&mut imports, narrow(module.imports.len()));
        for id in module.imports.clone() {
            let import = &IMPORTS[id - 1];
            let params = import
                .types
                .bytes()
                .map(|ty| if ty == b'i' { I32 } else { I64 });
            let ty = module.ty(params, &[I32], u32::from(import.name != "proc_exit"));
            name(&mut imports, "wasi_snapshot_preview1");
            name(&mut imports, import.name);
            imports.push(0);
            unsigned(&mut imports, ty);
        }
        let count = module.helpers.len() + self.order.len() + 1;
        unsigned(&mut functions, narrow(count));
        for id in module.helpers.clone() {
            let params = (0..self.helpers[id].arity).map(|_| I64);
            unsigned(&mut functions, module.ty(params, &[I64], 1));
        }
        for id in &self.order {
            let f = &self.functions[id.index()];
            let params = &self.types[wide(f.params.start)..wide(f.params.end)];
            let ty = module.ty(params.iter().copied(), &[I64], f.results);
            unsigned(&mut functions, ty);
        }
        unsigned(&mut functions, module.ty(std::iter::empty(), &[], 0));
        [imports, functions]
    }

    /// The memory, and the variables with the end of the stack and a second result.
    fn write_memory(&self, image: &mut Vec<u8>) {
        // A search can read a little after the end of a text.
        let size = usize::try_from(DATA).unwrap() + self.data.len() + 16;
        let mut memory = vec![1, 0];
        unsigned(&mut memory, narrow(size.div_ceil(PAGE)));
        section(image, 5, &memory);
        let mut globals = vec![2];
        for n in [DATA, 0] {
            globals.extend([I64, 1, CONST]);
            signed(&mut globals, n);
            globals.push(END);
        }
        section(image, 6, &globals);
    }

    fn write_data(&self, image: &mut Vec<u8>) {
        if self.data.is_empty() {
            return;
        }
        let mut start = vec![1, 0, CONST_32];
        signed(&mut start, DATA);
        start.push(END);
        unsigned(&mut start, narrow(self.data.len()));
        image.push(11);
        unsigned(image, narrow(start.len() + self.data.len()));
        image.extend(start);
        image.extend(&self.data);
    }

    fn code(&self, module: &Module, start: &Body) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.body.out.len() * 9 / 8 + (1 << 14));
        unsigned(
            &mut out,
            narrow(module.helpers.len() + self.order.len() + 1),
        );
        for &id in &module.helpers {
            let helper = &self.helpers[id];
            if id == 0 {
                let body = self.chosen_call();
                module.write(&mut out, &[], &body.out, calls(&body.calls, 0));
                continue;
            }
            let locals = vec![I64; wide(helper.locals)];
            let to = |&(at, id): &(u32, u16)| (wide(at), Callee::helper(id.into()));
            let calls = helper.calls.iter().map(to);
            module.write(&mut out, &locals, helper.code, calls);
        }
        for id in &self.order {
            let Function {
                code,
                calls: own,
                locals,
                ..
            } = &self.functions[id.index()];
            let all = |range: &Range<u32>| wide(range.start)..wide(range.end);
            let calls = calls(&self.body.calls[all(own)], wide(code.start));
            let (locals, code) = (&self.types[all(locals)], &self.body.out[all(code)]);
            module.write(&mut out, locals, code, calls);
        }
        module.write(&mut out, &[], &start.out, calls(&start.calls, 0));
        out
    }

    /// Make the system call with the number in the first argument, if the program uses it.
    /// Its words are in memory.
    fn chosen_call(&self) -> Body {
        let mut body = Body::default();
        for id in (1..32).filter(|&id| self.system >> id & 1 != 0) {
            body.get(0);
            body.number(id.into());
            body.ops(&[EQUAL, IF, crate::encode::EMPTY]);
            let id = usize::try_from(id).unwrap();
            for i in 0..arity(id) {
                body.load_heap(LOAD, SYSTEM_WORDS + 8 * i32::from(i));
            }
            body.call(CALL, Callee::helper(id));
            body.ops(&[RETURN, END]);
        }
        body.op(UNREACHABLE);
        body
    }
}

/// The places of calls in code that starts at `start`.
fn calls(
    calls: &[(u32, Callee)],
    start: usize,
) -> impl Iterator<Item = (usize, Callee)> + Clone + '_ {
    calls
        .iter()
        .map(move |&(at, callee)| (wide(at) - start, callee))
}
