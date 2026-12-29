//! Add just the helpers that the program reaches. The build of the compiler has
//! encoded them, so this copies their code and patches the calls.
use super::{Code, Exact, REGS};
use crate::runtime::Callee;
use faun_tiny::ssa::{Host, narrow, wide};

/// What has to happen before `main!`. Each step includes what the ones before
/// it provide.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Start {
    #[default]
    Plain,
    Argc,
    Heap,
    /// Report a stack overflow.
    Watched,
}

impl Code {
    pub(super) fn complete(&mut self) {
        let mut entries = [0; 256];
        if self.start == Start::Watched {
            self.primitive(Exact::Watch.into(), &mut entries);
            self.primitive(Exact::Overflow.into(), &mut entries);
        }
        if !self.constants.is_empty() {
            self.primitive(Host::Freeze.into(), &mut entries);
        }
        let mut i = 0;
        loop {
            while i < self.calls.len() {
                let at = wide(self.calls[i]);
                self.primitive(self.pending(at), &mut entries);
                i += 1;
            }
            let start = Callee::from(Exact::Start);
            if self.start < Start::Heap || entries[start.routine().unwrap()] != 0 {
                break;
            }
            self.primitive(start, &mut entries);
        }
        self.start_program();
        if self.start == Start::Watched {
            self.call(Exact::Watch);
            self.helper_address(REGS[0], Exact::Overflow.into());
        }
        match self.start {
            Start::Plain => (),
            Start::Argc => self.point_to_argc(),
            Start::Heap | Start::Watched => self.enter_heap(),
        }
        for at in std::mem::take(&mut self.calls) {
            let at = wide(at);
            let target = self.pending(at);
            let start = target
                .routine()
                .map_or_else(|| wide(self.functions[target.0].0), |id| entries[id]);
            assert_ne!(start, 0);
            self.patch(at, start);
        }
    }

    fn primitive(&mut self, callee: Callee, entries: &mut [usize]) {
        let Some(id) = callee.routine().filter(|&id| entries[id] == 0) else {
            return;
        };
        let helper = &self.helpers[id];
        if helper.heap {
            self.start = self.start.max(Start::Heap);
        }
        let end = narrow(self.position());
        self.calls.extend(helper.calls.iter().map(|at| end + at));
        self.append(helper.code);
        entries[id] = self.position();
    }
}
