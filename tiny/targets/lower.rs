//! Lower the shared primitive definitions to register operations once, at
//! compiler build time. No target code is made until a program asks for it.
#[path = "../src/binary.rs"]
pub mod binary;
use binary::Bin;
#[path = "runtime/steps.rs"]
mod steps;

use std::{collections::BTreeMap, env, fmt::Write, fs, path::PathBuf};
use steps::{HEAP_SLOT, Op, Step};

fn main() {
    println!("cargo:rerun-if-changed=../runtime");
    println!("cargo:rerun-if-changed=../../src/binary.rs");
    println!("cargo:rerun-if-changed=../lower.rs");
    println!("cargo:rerun-if-env-changed=TINY_STRESS");
    let mut source = String::new();
    let system = match env!("CARGO_PKG_NAME") {
        "faun-tiny-x86-64" => System::X86,
        "faun-tiny-wasm32" => System::Wasm,
        _ => System::Arm,
    };
    let own = matches!(system, System::Wasm).then_some("wasm");
    let shared = ["system", "heap", "lists", "tasks", "big", "text", "calls"];
    for name in shared.into_iter().chain(own) {
        source.push_str(&fs::read_to_string(format!("../runtime/{name}.ops")).unwrap());
        source.push('\n');
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut parser = Parser::new(&source, system);
    fs::write(out.join("routines.rs"), parser.program()).unwrap();
    fs::write(out.join("names.rs"), parser.exports()).unwrap();
    if matches!(system, System::Arm) {
        fs::write(
            out.join("macos.rs"),
            Parser::new(&source, System::Mac).program(),
        )
        .unwrap();
    }
}

#[derive(Clone, Copy)]
enum System {
    X86,
    Arm,
    Mac,
    Wasm,
}

/// What `call` does on WebAssembly, by its number from one on, and how many of its
/// arguments count. The library makes calls with higher numbers.
const PRIMITIVES: [(&str, usize); 20] = [
    ("grow_memory", 1),
    ("fd_write", 3),
    ("write_pieces", 2),
    ("fd_read", 3),
    ("proc_exit", 1),
    ("args_sizes_get", 2),
    ("args_get", 2),
    ("fd_pread", 4),
    ("fd_pwrite", 4),
    ("fd_filestat_get", 2),
    ("fd_sync", 1),
    ("fd_close", 1),
    ("path_open", 4),
    ("path_rename", 6),
    ("path_unlink_file", 3),
    ("random_get", 2),
    ("clock_time_get", 3),
    ("poll_oneoff", 4),
    ("environ_sizes_get", 2),
    ("environ_get", 2),
];

impl System {
    fn constants(self) -> BTreeMap<&'static str, u64> {
        let sys = |x86, arm, mac, wasm| match self {
            Self::X86 => x86,
            Self::Arm => arm,
            Self::Mac => mac,
            Self::Wasm => wasm,
        };
        BTreeMap::from([
            ("MACOS", sys(0, 0, 1, 0)),
            ("STRESS", u64::from(env::var_os("TINY_STRESS").is_some())),
            ("PAGE", sys(4096, 4096, 16384, 4096)),
            ("OUTPUT", 1 << 20),
            ("OUTPUT_MAX", 1 << 16),
            ("GLOBALS", 1 << 14),
            ("ANONYMOUS", sys(34, 34, 0x1002, 0)),
            ("NORESERVE", sys(0x4000, 0x4000, 64, 0)),
            ("MMAP", sys(9, 222, 197, 0)),
            ("MUNMAP", sys(11, 215, 73, 0)),
            // macOS can't move pages.
            ("MREMAP", sys(25, 216, 0, 0)),
            ("MADVISE", sys(28, 233, 0, 0)),
            ("MINCORE", sys(27, 232, 0, 0)),
            ("HUGE", sys(1 << 21, 1 << 21, 0, 0)),
            ("MPROTECT", sys(10, 226, 74, 0)),
            ("READ", sys(0, 63, 3, 4)),
            ("WRITE", sys(1, 64, 4, 2)),
            ("WRITEV", sys(20, 66, 121, 3)),
            ("CLOSE", sys(3, 57, 6, 0)),
            ("AGAIN", sys(11u64, 11, 35, 6).wrapping_neg()),
            ("SIGACTION", sys(13, 134, 46, 0)),
            ("SIGALTSTACK", sys(131, 132, 53, 0)),
            // SA_SIGINFO and SA_ONSTACK. Linux on x86-64 needs SA_RESTORER.
            ("ON_SIGNAL", sys(0x0c00_0004, 0x0800_0004, 0x41 << 32, 0)),
            ("FAULT", sys(16, 16, 24, 0)),
            ("INTERRUPTED", sys(4u64, 4, 4, 27).wrapping_neg()),
            // Memory that a WebAssembly program has stays its own.
            ("KEEP_LOG", sys(25, 25, 25, 32)),
            ("WASM", sys(0, 0, 0, 1)),
            ("GROW", 1),
            ("ARGS_SIZES", 6),
            ("ARGS_GET", 7),
        ])
    }
}

struct Parser<'a> {
    tokens: Vec<&'a str>,
    at: usize,
    constants: BTreeMap<&'a str, u64>,
    system: System,
    functions: Vec<&'a str>,
    arity: BTreeMap<&'a str, usize>,
    names: Vec<&'a str>,
    literals: Vec<i64>,
    code: Vec<Step>,
    temp: u8,
    stack: i32,
    breaks: Vec<usize>,
    header: usize,
}

fn tokens(mut s: &str) -> Vec<&str> {
    let mut result = Vec::new();
    while !s.is_empty() {
        s = s.trim_start();
        if s.is_empty() {
            break;
        }
        if s.starts_with('#') {
            s = s.split_once('\n').unwrap().1;
            continue;
        }
        let len = if matches!(
            s.get(..2),
            Some("<<" | ">>" | "==" | "!=" | "<=" | ">=" | "&&")
        ) {
            2
        } else {
            s.find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .unwrap_or(s.len())
                .max(1)
        };
        result.push(&s[..len]);
        s = &s[len..];
    }
    result
}

fn index(n: usize) -> i32 {
    i32::try_from(n).unwrap()
}

impl<'a> Parser<'a> {
    fn new(source: &'a str, system: System) -> Self {
        let constants = system.constants();
        let tokens = tokens(source);
        let wasm = matches!(system, System::Wasm);
        let (mut functions, mut arity) = (vec!["call"], BTreeMap::from([("call", 5)]));
        if wasm {
            functions.clear();
        }
        functions.push("call_words");
        arity.insert("call_words", 2);
        for (name, n) in PRIMITIVES.into_iter().filter(|_| wasm) {
            functions.push(name);
            arity.insert(name, n);
        }
        functions.extend(tokens.windows(2).filter(|w| w[0] == "fn").map(|w| w[1]));
        assert!(functions.len() < 256);
        Self {
            tokens,
            at: 0,
            constants,
            system,
            functions,
            arity,
            names: vec![],
            literals: vec![],
            code: vec![],
            temp: 64,
            stack: 0,
            breaks: vec![],
            header: 0,
        }
    }

    fn peek(&self) -> &'a str {
        self.tokens[self.at]
    }
    fn next(&mut self) -> &'a str {
        self.at += 1;
        self.tokens[self.at - 1]
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.tokens.get(self.at) == Some(&s) {
            self.at += 1;
            true
        } else {
            false
        }
    }
    fn need(&mut self, s: &str) {
        assert!(
            self.eat(s),
            "expected {s} after {:?}",
            &self.tokens[self.at.saturating_sub(16)..self.at]
        );
    }
    fn local(&mut self, name: &'a str) -> u8 {
        let i = self
            .names
            .iter()
            .position(|&s| s == name)
            .unwrap_or_else(|| {
                self.names.push(name);
                self.names.len() - 1
            });
        assert!(i < 63);
        u8::try_from(i + 1).unwrap()
    }
    fn constant(&mut self, n: u64) -> u8 {
        let n = n.cast_signed();
        let i = self
            .literals
            .iter()
            .position(|&v| v == n)
            .unwrap_or_else(|| {
                self.literals.push(n);
                self.literals.len() - 1
            });
        HEAP_SLOT + 1 + u8::try_from(i).unwrap()
    }
    fn literal(&self, r: u8) -> Option<u64> {
        (r > HEAP_SLOT).then(|| self.literals[usize::from(r - HEAP_SLOT - 1)].cast_unsigned())
    }
    fn emit(&mut self, op: Op, a: u8, b: u8, n: i32) -> u8 {
        let to = self.temp;
        self.temp += 1;
        assert!(self.temp < HEAP_SLOT);
        self.code.push(Step(op, to, a, b, n));
        to
    }
    fn function(&self, name: &str) -> i32 {
        index(
            self.functions
                .iter()
                .position(|&s| s == name)
                .unwrap_or_else(|| panic!("unknown helper {name}")),
        )
    }
    // An address temporary has just one use. Both encoders can fold
    // small constant byte offsets into the load or store.
    fn address(&mut self, p: u8) -> (u8, i32) {
        if (64..HEAP_SLOT).contains(&p)
            && let Some(&Step(Op::Binary(Bin::Add), d, a, b, _)) = self.code.last()
            && d == p
            && let Some(n) = self.literal(b)
            && let Ok(n) = i32::try_from(n.cast_signed())
        {
            self.code.pop();
            return (a, n);
        }
        (p, 0)
    }
    // Fold the address before computing the value to store.
    fn memory(&mut self, name: &str, size: u8) -> u8 {
        let p = self.expr(0);
        let (a, n) = self.address(p);
        if name.starts_with("load") {
            self.need(")");
            return self.emit(Op::Load(size), a, 0, n);
        }
        self.need(",");
        let x = self.expr(0);
        self.need(")");
        self.code.push(Step(Op::Store(size), 0, a, x, n));
        0
    }
    fn call(&mut self, name: &'a str) -> u8 {
        if let Some(size) = width(name) {
            return self.memory(name, size);
        }
        let mut args = vec![];
        while !self.eat(")") {
            args.push(self.expr(0));
            if self.peek() != ")" {
                self.need(",");
            }
        }
        match (self.primitive(name, &mut args), args.as_slice()) {
            ("stack", [size]) => {
                self.stack += (i32::try_from(self.literal(*size).unwrap()).unwrap() + 7) & !7;
                self.emit(Op::Stack, 0, 0, self.stack)
            }
            ("second", []) => self.emit(Op::Second, 0, 0, 0),
            ("log", [x]) => self.emit(Op::Log, *x, 0, 0),
            ("ctz", [x]) => self.emit(Op::Ctz, *x, 0, 0),
            ("same", [at, bytes]) => self.emit(Op::Same, *at, *bytes, 0),
            ("copy16", [to, from, offset]) => {
                let offset = i32::try_from(self.literal(*offset).unwrap()).unwrap();
                self.code.push(Step(Op::Copy, 0, *to, *from, offset));
                0
            }
            ("tofloat", [x]) => self.emit(Op::Float, *x, 0, 0),
            ("mulhi", [a, b]) => self.emit(Op::High, *a, *b, 0),
            ("sar", [a, b]) => self.emit(Op::Sar, *a, *b, 0),
            ("is_small", [x]) => self.is_small(*x, Bin::Lt),
            ("is_large", [x]) => self.is_small(*x, Bin::Ge),
            ("digits_of", [x]) => self.digits_of(*x),
            ("slt", [a, b]) if *a > HEAP_SLOT => self.emit(Op::Above, *b, *a, 0),
            ("slt", [a, b]) => self.emit(Op::Signed, *a, *b, 0),
            (name, _) => {
                self.check_arity(name, args.len());
                for (i, x) in args.into_iter().enumerate() {
                    self.code.push(Step(Op::Arg, 0, x, 0, index(i)));
                }
                self.emit(Op::Call, 0, 0, self.function(name))
            }
        }
    }
    /// WebAssembly has a function for each system call, and none for the high half of a
    /// product.
    fn primitive(&self, name: &'a str, args: &mut Vec<u8>) -> &'a str {
        match name {
            _ if !matches!(self.system, System::Wasm) => name,
            "mulhi" => "high_half",
            "call" => {
                let number = self.literal(args.remove(0)).unwrap();
                let name = self.functions[usize::try_from(number).unwrap()];
                args.truncate(self.arity[name]);
                name
            }
            _ => name,
        }
    }
    /// Whether the three highest bits of an integer are the same, or with `Ge`
    /// whether they differ.
    fn is_small(&mut self, x: u8, test: Bin) -> u8 {
        let [bits, one, two] = [61, 1, 2].map(|n| self.constant(n));
        let top = self.emit(Op::Sar, x, bits, 0);
        let sum = self.emit(Op::Binary(Bin::Add), top, one, 0);
        self.emit(Op::Binary(test), sum, two, 0)
    }
    /// The address in the low 48 bits.
    fn digits_of(&mut self, x: u8) -> u8 {
        let tag = self.constant(16);
        let shifted = self.emit(Op::Binary(Bin::Shl), x, tag, 0);
        self.emit(Op::Binary(Bin::Shr), shifted, tag, 0)
    }
    fn check_arity(&mut self, name: &'a str, n: usize) {
        assert!(n <= 5, "too many arguments for {name}");
        assert_eq!(*self.arity.entry(name).or_insert(n), n, "arity of {name}");
    }
    fn unary(&mut self, s: &str) -> u8 {
        let b = self.atom();
        if let Some(x) = self.literal(b) {
            return self.constant(match s {
                "!" => u64::from(x == 0),
                "-" => x.wrapping_neg(),
                _ => !x,
            });
        }
        let a = self.constant(if s == "~" { u64::MAX } else { 0 });
        match s {
            "!" => self.emit(Op::Binary(Bin::Eq), b, a, 0),
            "-" => self.emit(Op::Binary(Bin::Sub), a, b, 0),
            _ => self.emit(Op::Binary(Bin::Xor), b, a, 0),
        }
    }
    fn atom(&mut self) -> u8 {
        let s = self.next();
        if s == "(" {
            let r = self.expr(0);
            self.need(")");
            return r;
        }
        if matches!(s, "!" | "-" | "~") {
            return self.unary(s);
        }
        if s == "heap" {
            return HEAP_SLOT;
        }
        if let Some(&n) = self.constants.get(s) {
            return self.constant(n);
        }
        if s.as_bytes()[0].is_ascii_digit() {
            return self.constant(number(s));
        }
        if self.eat("(") {
            return self.call(s);
        }
        assert!(
            self.names.contains(&s),
            "undefined {s} at {:?}",
            &self.tokens[self.at.saturating_sub(10)..self.at]
        );
        self.local(s)
    }
    fn expr(&mut self, min: u8) -> u8 {
        let mut a = self.atom();
        loop {
            let (p, op) = match self.peek() {
                "|" => (1, Bin::Or),
                "^" => (2, Bin::Xor),
                "&" => (3, Bin::And),
                "==" => (4, Bin::Eq),
                "!=" => (4, Bin::Ne),
                "<" => (5, Bin::Lt),
                "<=" => (5, Bin::Le),
                ">" => (5, Bin::Gt),
                ">=" => (5, Bin::Ge),
                "<<" => (6, Bin::Shl),
                ">>" => (6, Bin::Shr),
                "+" => (7, Bin::Add),
                "-" => (7, Bin::Sub),
                "*" => (8, Bin::Mul),
                "/" => (8, Bin::Div),
                "%" => (8, Bin::Rem),
                _ => break,
            };
            if p <= min {
                break;
            }
            self.at += 1;
            let b = self.expr(p);
            a = if let (Some(x), Some(y)) = (self.literal(a), self.literal(b)) {
                self.constant(fold(op, x, y))
            } else {
                self.binary(op, a, b)
            };
        }
        a
    }
    /// Use the cheaper of two operations with the same result.
    fn binary(&mut self, op: Bin, a: u8, b: u8) -> u8 {
        let (op, b) = match (op, self.literal(b)) {
            (Bin::Mul, Some(n)) if n.is_power_of_two() => {
                (Bin::Shl, self.constant(n.trailing_zeros().into()))
            }
            (Bin::Sub, Some(n)) => (Bin::Add, self.constant(n.wrapping_neg())),
            _ => (op, b),
        };
        if op == Bin::Add
            && let Some(more) = self.literal(b)
            && let (x, n) = self.address(a)
            && x != a
        {
            let sum = self.constant(more.wrapping_add_signed(n.into()));
            return self.emit(Op::Binary(op), x, sum, 0);
        }
        self.emit(Op::Binary(op), a, b, 0)
    }
    fn block(&mut self) {
        self.need("{");
        while !self.eat("}") {
            self.statement();
        }
    }

    /// Push a jump for each part of a condition with `&&`, taken when it is false.
    fn condition(&mut self) -> Vec<usize> {
        let mut jumps = vec![];
        loop {
            let cond = self.expr(0);
            if (64..HEAP_SLOT).contains(&cond)
                && let Some(step) = self.code.last_mut()
                && step.1 == cond
                && comparison(step.0)
            {
                step.1 = 0;
            } else {
                self.code.push(Step(Op::Zero, 0, cond, 0, 0));
            }
            jumps.push(self.code.len() - 1);
            if !self.eat("&&") {
                return jumps;
            }
        }
    }

    fn branch(&mut self, name: &str) {
        let top = self.code.len();
        let tests = self.condition();
        if name == "while" {
            let old = std::mem::replace(&mut self.header, top);
            let start = self.breaks.len();
            self.block();
            self.code.push(Step(Op::Jump, 0, 0, 0, index(top)));
            let breaks = self.breaks.split_off(start);
            self.land(&breaks);
            self.header = old;
        } else {
            self.block();
            if self.eat("else") {
                let skip = self.code.len();
                self.code.push(Step(Op::Jump, 0, 0, 0, 0));
                self.land(&tests);
                if self.peek() == "if" {
                    self.statement();
                } else {
                    self.block();
                }
                self.code[skip].4 = index(self.code.len());
                return;
            }
        }
        self.land(&tests);
    }

    /// Let jumps go to the next step.
    fn land(&mut self, jumps: &[usize]) {
        let end = index(self.code.len());
        for &i in jumps {
            self.code[i].4 = end;
        }
    }
    fn statement(&mut self) {
        // Values with the same number share a slot, so reuse few numbers.
        if self.temp > 100 {
            self.temp = 64;
        }
        let name = self.next();
        if matches!(name, "if" | "while") {
            self.branch(name);
            return;
        }
        match name {
            "exit" | "return" => {
                let op = if name == "exit" { Op::Exit } else { Op::Return };
                let a = self.expr(0);
                let b = if self.eat(",") { self.expr(0) } else { 0 };
                self.code.push(Step(op, 0, a, b, 0));
            }
            "break" | "continue" => {
                if name == "break" {
                    self.breaks.push(self.code.len());
                }
                self.code.push(Step(Op::Jump, 0, 0, 0, index(self.header)));
            }
            _ if self.eat("(") => {
                if self.call(name) != 0 {
                    self.code.last_mut().unwrap().1 = 0;
                }
            }
            _ => {
                self.need("=");
                let from = self.expr(0);
                let to = self.local(name);
                if (64..HEAP_SLOT).contains(&from) {
                    self.code.last_mut().unwrap().1 = to;
                } else {
                    self.code.push(Step(Op::Move, to, from, 0, 0));
                }
            }
        }
        self.need(";");
    }
    fn body(&mut self, name: &'a str) {
        self.names.clear();
        self.literals.clear();
        self.code.clear();
        self.stack = 0;
        self.temp = 64;
        self.need("(");
        while !self.eat(")") {
            let arg = self.next();
            let to = self.local(arg);
            self.code
                .push(Step(Op::Input, to, 0, 0, index(self.code.len())));
            if !self.eat(",") {
                self.need(")");
                break;
            }
        }
        self.check_arity(name, self.code.len());
        self.block();
        let zero = self.constant(0);
        self.code.push(Step(Op::Return, 0, zero, 0, 0));
    }
    /// Repeat a short test at the end of its loop, in place of the jump to it. The loops
    /// of WebAssembly can't have a second entry.
    fn rotate(&mut self) {
        if matches!(self.system, System::Wasm) {
            return;
        }
        let zero = self.constant(0);
        let mut i = 0;
        while i < self.code.len() {
            let Step(op, .., top) = self.code[i];
            i += 1;
            if op != Op::Jump || top >= index(i) {
                continue;
            }
            let top = usize::try_from(top).unwrap();
            let test = &self.code[top..(top + 3).min(i - 1)];
            let Some(n) = test.iter().position(|s| s.branch()) else {
                continue;
            };
            let mut test = test[..=n].to_vec();
            let Step(op, _, a, b, exit) = test[n];
            let (op, b) = match op {
                Op::Zero => (Bin::Eq, zero),
                Op::Binary(op) => (op.on_edge(false), b),
                _ => continue,
            };
            if exit != index(i) || test[..n].iter().any(|s| s.0 == Op::Call) {
                continue;
            }
            // The jump leaves when the test is false, so the repeated test is
            // the inverse one.
            test[n] = Step(Op::Binary(op), 0, a, b, index(top + n + 1));
            let more = index(n);
            let end = index(i);
            for step in self.code.iter_mut().chain(&mut test) {
                if step.branch() && step.4 >= end {
                    step.4 += more;
                } else if step.0 == Op::Jump && step.4 == index(top) {
                    step.4 = index(i - 1);
                }
            }
            self.code.splice(i - 1..i, test);
            i += n;
        }
    }
    fn program(&mut self) -> String {
        let mut result = String::from("&[");
        let wasm = matches!(self.system, System::Wasm);
        let mut count = if wasm { 1 + PRIMITIVES.len() } else { 2 };
        while self.at < self.tokens.len() {
            if self.eat("const") {
                let name = self.next();
                self.need("=");
                let n = number(self.next());
                assert!(self.constants.insert(name, n).is_none());
                self.need(";");
                continue;
            }
            // Keep the registers of short helpers that call this one, apart
            // from the arguments they pass it.
            let cold = self.eat("cold");
            self.need("fn");
            let name = self.next();
            assert_eq!(self.function(name), index(count), "duplicate {name}");
            count += 1;
            self.body(name);
            eliminate(&mut self.code, &self.literals);
            self.rotate();
            compare_counts(&mut self.code, &self.literals);
            combine(&mut self.code, &self.literals);
            shorten(&mut self.code, &self.literals);
            let slots = if wasm { 0 } else { assign(&mut self.code) };
            let heap = self
                .code
                .iter()
                .any(|s| s.2 == HEAP_SLOT || s.3 == HEAP_SLOT);
            let calls = self.code.iter().any(|s| s.0 == Op::Call);
            writeln!(
                result,
                "Routine {{ cold: {cold}, heap: {heap}, calls: {calls}, slots: {slots}, stack: {}, constants: &{:?}, code: &{:?} }},",
                self.stack, self.literals, self.code
            )
            .unwrap();
        }
        result.push(']');
        result
            .replace("Step(", "Step(Op::")
            .replace("Binary(", "Binary(Bin::")
    }
}

fn width(s: &str) -> Option<u8> {
    match s {
        "load" | "store" => Some(8),
        "load8" | "store8" => Some(1),
        "load16" | "store16" => Some(2),
        "load32" | "store32" => Some(4),
        _ => None,
    }
}
fn number(s: &str) -> u64 {
    s.strip_prefix("0x").map_or_else(
        || s.parse().unwrap(),
        |v| u64::from_str_radix(v, 16).unwrap(),
    )
}
fn fold(op: Bin, x: u64, y: u64) -> u64 {
    match op {
        Bin::Add => x.wrapping_add(y),
        Bin::Sub => x.wrapping_sub(y),
        Bin::Mul => x.wrapping_mul(y),
        Bin::Div => x / y,
        Bin::Rem => x % y,
        Bin::Shl => x << y,
        Bin::Shr => x >> y,
        Bin::And => x & y,
        Bin::Or => x | y,
        Bin::Xor => x ^ y,
        Bin::Eq => u64::from(x == y),
        Bin::Ne => u64::from(x != y),
        Bin::Lt => u64::from(x < y),
        Bin::Le => u64::from(x <= y),
        Bin::Gt => u64::from(x > y),
        Bin::Ge => u64::from(x >= y),
        _ => unreachable!(),
    }
}

// Remove dead arms for system constants, including all calls they contain.
fn reachable(code: &mut [Step], literals: &[i64]) -> Vec<bool> {
    let mut live = vec![false; code.len()];
    let mut work = vec![0];
    while let Some(mut i) = work.pop() {
        while !live[i] {
            live[i] = true;
            let Step(op, _, a, _, to) = code[i];
            if matches!(op, Op::Return | Op::Exit) {
                break;
            }
            if op == Op::Zero && a > HEAP_SLOT {
                let dest = if literals[usize::from(a - HEAP_SLOT - 1)] == 0 {
                    to
                } else {
                    index(i + 1)
                };
                code[i] = Step(Op::Jump, 0, 0, 0, dest);
            }
            if code[i].branch() {
                work.push(usize::try_from(code[i].4).unwrap());
                if code[i].0 == Op::Jump {
                    break;
                }
            }
            i += 1;
        }
    }
    live
}

const fn comparison(op: Op) -> bool {
    matches!(op, Op::Signed | Op::Above) || matches!(op, Op::Binary(bin) if bin.compares())
}

impl Step {
    const fn branch(self) -> bool {
        self.1 == 0
            && (matches!(self.0, Op::Jump | Op::Zero | Op::Bits(_) | Op::Ones(_))
                || comparison(self.0))
    }
}

fn eliminate(code: &mut Vec<Step>, literals: &[i64]) {
    let mut live = reachable(code, literals);
    let mut at = vec![0; code.len()];
    let mut next = 0;
    for (i, step) in code.iter().enumerate() {
        at[i] = next;
        if live[i] && !(step.0 == Op::Jump && step.4 == index(i + 1)) {
            next += 1;
        } else {
            live[i] = false;
        }
    }
    let mut keep = live.into_iter();
    code.retain_mut(|step| {
        if !keep.next().unwrap() {
            return false;
        }
        if step.branch() {
            step.4 = at[usize::try_from(step.4).unwrap()];
        }
        true
    });
}

/// Compare counts of references with all ones in 32 bits.
fn compare_counts(code: &mut [Step], literals: &[i64]) {
    for i in 0..code.len() {
        let Step(op, 0, a, b, n) = code[i] else {
            continue;
        };
        let any = match op {
            Op::Binary(Bin::Eq) => true,
            Op::Binary(Bin::Ne) => false,
            _ => continue,
        };
        let short = |s: &Step| s.1 != a || s.0 == Op::Load(4);
        let before = if a < 64 { &*code } else { &code[i - 1..i] };
        if b > HEAP_SLOT
            && literals[usize::from(b - HEAP_SLOT - 1)] == 0xffff_ffff
            && before.iter().all(short)
        {
            code[i] = Step(Op::Ones(any), 0, a, 0, n);
        }
    }
}

/// Use one operation for a test of some bits, and for a word in a list. Only the next
/// step reads the values that this leaves out.
fn combine(code: &mut Vec<Step>, literals: &[i64]) {
    let is =
        |v: u8, number: i64| v > HEAP_SLOT && literals[usize::from(v - HEAP_SLOT - 1)] == number;
    let passed = |v: u8, to: u8| v == to && (64..HEAP_SLOT).contains(&v);
    for i in 1..code.len() {
        let Step(op, to, a, b, n) = code[i];
        let Step(before, from, left, right, _) = code[i - 1];
        let skip = Step(Op::Jump, 0, 0, 0, index(i));
        let test = match op {
            Op::Zero => Some(true),
            Op::Binary(Bin::Ne) if is(b, 0) => Some(true),
            Op::Binary(Bin::Eq) if is(b, 0) => Some(false),
            _ => None,
        };
        if let Some(any) = test
            && to == 0
            && before == Op::Binary(Bin::And)
            && passed(from, a)
        {
            code[i] = Step(Op::Bits(any), 0, left, right, n);
            code[i - 1] = skip;
        } else if op == Op::Load(8)
            && before == Op::Binary(Bin::Add)
            && passed(from, a)
            && let Some(Step(Op::Binary(Bin::Shl), scaled, item, by, _)) =
                i.checked_sub(2).map(|i| code[i])
            && passed(scaled, right)
            && is(by, 3)
        {
            code[i] = Step(Op::Item, to, left, item, n);
            code[i - 1] = skip;
            code[i - 2] = Step(Op::Jump, 0, 0, 0, index(i - 1));
        }
    }
    eliminate(code, literals);
}

/// Jump straight to where a chain of jumps ends, and never over another jump.
fn shorten(code: &mut Vec<Step>, literals: &[i64]) {
    for i in 0..code.len() {
        if let Some(&Step(Op::Jump, 0, .., to)) = code.get(i + 1)
            && code[i].branch()
            && code[i].4 == index(i + 2)
            && let Some((op, b)) = opposite(code[i])
            && !code.iter().any(|s| s.branch() && s.4 == index(i + 1))
        {
            code[i] = Step(op, 0, code[i].2, b, to);
            code[i + 1].4 = index(i + 2);
        }
        for _ in 0..8 {
            if code[i].branch()
                && let Step(Op::Jump, .., to) = code[usize::try_from(code[i].4).unwrap()]
            {
                code[i].4 = to;
            }
        }
    }
    eliminate(code, literals);
}

/// The test that jumps when this one doesn't.
const fn opposite(Step(op, _, a, b, _): Step) -> Option<(Op, u8)> {
    Some(match op {
        Op::Zero => (Op::Bits(false), a),
        Op::Bits(any) => (Op::Bits(!any), b),
        Op::Ones(all) => (Op::Ones(!all), 0),
        Op::Binary(op) => (Op::Binary(op.on_edge(false)), b),
        _ => return None,
    })
}

const fn bit(v: u8) -> u128 {
    if v == 0 || v >= HEAP_SLOT { 0 } else { 1 << v }
}

fn mark(table: &mut [u128; 128], mut vars: u128, mask: u128) {
    while vars != 0 {
        table[usize::try_from(vars.trailing_zeros()).unwrap()] |= mask;
        vars &= vars - 1;
    }
}

// This small graph belongs to the compiler build. Compiling Faun programs
// needs neither a liveness walk nor a register allocator for these routines.
fn interference(code: &[Step]) -> ([u128; 128], [u128; 128]) {
    let mut avoid = [1u128; 128];
    let x86 = env!("CARGO_PKG_NAME") == "faun-tiny-x86-64";
    let mut live = vec![0u128; code.len() + 1];
    let mut edges = [0u128; 128];
    loop {
        let mut changed = false;
        for (i, &Step(op, d, a, b, n)) in code.iter().enumerate().rev() {
            let after = match op {
                Op::Jump => live[usize::try_from(n).unwrap()],
                _ if code[i].branch() => live[i + 1] | live[usize::try_from(n).unwrap()],
                Op::Return | Op::Exit => 0,
                _ => live[i + 1],
            };
            let across = after & !bit(d);
            if d != 0 {
                edges[usize::from(d)] |= across;
                mark(&mut edges, across, bit(d));
            }
            let before = across | bit(a) | bit(b);
            // A slot is the index of a register in REGS, plus one.
            // The first five carry arguments. Linux on arm64 also uses
            // x8 for system calls. On x86 division requires rdx and
            // variable shifts use cl.
            let (vars, reserved) = match op {
                Op::Input => (bit(d), 0x3e ^ bit(d)),
                Op::Call => (across, if x86 { 0x3e } else { 0x13e }),
                Op::Binary(Bin::Div | Bin::Rem) | Op::High if x86 => (across | bit(b), bit(2)),
                Op::Binary(Bin::Shl | Bin::Shr) | Op::Sar if x86 && b <= HEAP_SLOT => {
                    (after | bit(a), bit(3))
                }
                _ => (0, 0),
            };
            mark(&mut avoid, vars, reserved);

            changed |= live[i] != before;
            live[i] = before;
        }
        if !changed {
            break;
        }
    }
    assert_eq!(live[0], 0, "read of an uninitialized local");
    (edges, avoid)
}
fn assign(code: &mut [Step]) -> u8 {
    let (edges, avoid) = interference(code);
    let mut colors = [0u8; 128];
    let mut slots = 0;
    for v in 1..128 {
        let mut used = avoid[v];
        let mut edges = edges[v];
        while edges != 0 {
            used |= 1 << colors[usize::try_from(edges.trailing_zeros()).unwrap()];
            edges &= edges - 1;
        }
        colors[v] = u8::try_from(used.trailing_ones()).unwrap();
    }
    for Step(_, d, a, b, _) in code {
        for v in [d, a, b] {
            if *v < HEAP_SLOT {
                *v = colors[usize::from(*v)];
                slots = slots.max(*v);
            }
        }
    }
    slots
}

impl Parser<'_> {
    // Bind calls by name. An unmatched Host or Own variant is a Rust error.
    fn exports(&self) -> String {
        let mut out = String::new();
        for (kind, names) in [
            (
                "Host",
                "equal_words equal_part arg_nat arg_size arg_side print_word print_int print_fixed repeat_word flatten write_bytes flush output array array_over roomy_array cons concat concat_part prefix suffix reverse rotate swap append grow round_word integer_part fresh set_word is_ascii is_utf8 number_text append_number fixed_text split_text split_places split_prefix copy_part read_line read_all hex_text sublist copy_slice freeze demand pin compare_f64 floor sort equal_numbers sort_numbers hold drop manage release_rest renew take_item vacate take_field private report_error exit system_word system_list system_call system_read system_result system_load system_store system_start open_task pause_task resume_task close_task arguments array_size",
            ),
            (
                "Own",
                "add sub nat_sub mul mul_index div rem div_rem and or xor shl shr min max compare word nat double hold_number drop_number pin_number mark_field mark_items drop_slot release start watch overflow",
            ),
        ] {
            if kind == "Host" {
                out.push_str("#[expect(clippy::too_many_lines, reason=\"one generated arm per host operation\")]\n");
            }
            writeln!(
                out,
                "impl From<{kind}> for Callee {{ fn from(r:{kind})->Self {{ Self::helper(match r {{"
            )
            .unwrap();
            for name in names.split_whitespace() {
                let variant = camel_case(name);
                let target = match (kind, name) {
                    ("Own", "nat_sub") => "natural_sub".to_owned(),
                    ("Own", "word") => "low_word".to_owned(),
                    ("Own", "nat") => "word_natural".to_owned(),
                    (_, "release" | "start" | "watch" | "overflow") => name.to_owned(),
                    _ if kind == "Host" || name.contains('_') => name.to_owned(),
                    ("Own", _) => format!("exact_{name}"),
                    _ => unreachable!(),
                };
                writeln!(out, "{kind}::{variant} => {},", self.function(&target)).unwrap();
            }
            if kind == "Host" {
                out.push_str("Host::RotateRight|Host::UnsignedDiv|Host::Frame|Host::Enter|Host::Leave=>unreachable!(),");
            }
            out.push_str("}) } }\n");
        }
        self.export_constants(&mut out);
        out
    }

    /// The emitter allocates and releases small objects itself.
    fn export_constants(&self, out: &mut String) {
        for name in ["new_record", "order_f64"] {
            if matches!(self.system, System::Wasm) {
                let (constant, id) = (name.to_uppercase(), self.function(name));
                writeln!(
                    out,
                    "pub(crate) const {constant}: Callee = Callee::helper({id});"
                )
                .unwrap();
            }
        }
        for name in ["SLOTS", "RECORDS", "SMALL_MAX"] {
            let value = self.constants[name];
            writeln!(out, "pub(crate) const {name}: i32 = {value};").unwrap();
        }
        let stress = self.constants["STRESS"] != 0;
        writeln!(out, "pub(crate) const STRESS: bool = {stress};").unwrap();
    }
}

fn camel_case(name: &str) -> String {
    let mut variant = String::new();
    for part in name.split('_') {
        variant.push_str(&part[..1].to_ascii_uppercase());
        variant.push_str(&part[1..]);
    }
    variant
}
