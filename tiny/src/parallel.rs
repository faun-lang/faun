// Each worker takes the next file or group of functions when ready.
// Source order determines the result and which error is reported first.
use std::sync::{
    OnceLock,
    atomic::{AtomicUsize, Ordering},
};

pub(crate) fn map<'a, T: Sync, U: Send + Sync>(
    input: &'a [T],
    jobs: usize,
    f: impl Fn(&'a T) -> U + Sync,
) -> Vec<U> {
    if jobs < 2 || input.len() < 2 {
        return input.iter().map(f).collect();
    }
    let next = AtomicUsize::new(0);
    let slots: Vec<_> = input.iter().map(|_| OnceLock::new()).collect();
    let batch = (input.len() / 1024).clamp(1, 64);
    let work = || loop {
        let start = next.fetch_add(batch, Ordering::Relaxed);
        if start >= input.len() {
            break;
        }
        for i in start..(start + batch).min(input.len()) {
            slots[i].get_or_init(|| f(&input[i]));
        }
    };
    std::thread::scope(|s| {
        for _ in 1..jobs.min(input.len()) {
            s.spawn(work);
        }
        work();
    });
    slots.into_iter().map(|s| s.into_inner().unwrap()).collect()
}
