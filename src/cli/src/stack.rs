// Recursive passes follow the nesting of the source. A thread lets us
// reserve enough stack for deep programs without committing it all.
pub(crate) fn run<T: Send + 'static>(compile: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .name("faun".to_owned())
        .stack_size(512 << 20)
        .spawn(compile)
        .expect("the compiler thread starts")
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}
