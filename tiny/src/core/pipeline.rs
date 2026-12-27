//! Generate code while the front end is still running. The front end hands
//! over finished functions in batches, and each batch becomes one part of the
//! image. Batches depend only on the program, so any number of workers
//! produces the same bytes.
use crate::native::{Code, Part};
use crate::ssa::Ssa;
use std::sync::{Mutex, mpsc};

type Batch = (usize, Vec<(usize, Ssa)>);

// Starting a thread takes longer than compiling a small program. The first
// instructions stay on the front end's thread, and later batches move away.
const LOCAL: usize = 8192;
const BATCH: usize = 2048;

/// Run `front`, giving it a function that accepts each finished body.
pub(crate) fn run<T>(
    jobs: usize,
    front: impl FnOnce(&mut dyn FnMut(usize, &mut Ssa)) -> Result<T, String>,
) -> Result<Vec<Part>, String> {
    let (send, receive) = mpsc::channel::<Batch>();
    let receive = Mutex::new(receive);
    let parts = Mutex::new(Vec::new());
    let spare = Mutex::new(Vec::new());
    let work = |code: &mut Code| {
        loop {
            let next = receive.lock().unwrap().recv();
            let Ok((index, mut batch)) = next else { break };
            for (id, f) in &batch {
                code.push(*id, f);
            }
            parts.lock().unwrap().push((index, code.take()));
            spare.lock().unwrap().extend(batch.drain(..).map(|x| x.1));
        }
    };
    let mut code = Code::default();
    std::thread::scope(|scope| {
        let (mut index, mut size) = (0, 0);
        let mut batch = vec![];
        front(&mut |id, f| {
            size += f.all().len();
            let local = index == 0 || jobs < 2;
            if local {
                code.push(id, f);
            } else {
                let empty = spare.lock().unwrap().pop().unwrap_or_default();
                batch.push((id, std::mem::replace(f, empty)));
            }
            if size < if index == 0 { LOCAL } else { BATCH } {
                return;
            }
            if local {
                parts.lock().unwrap().push((index, code.take()));
            } else {
                send.send((index, std::mem::take(&mut batch))).unwrap();
            }
            if index == 0 {
                for _ in 1..jobs {
                    scope.spawn(|| work(&mut Code::default()));
                }
            }
            (index, size) = (index + 1, 0);
        })?;
        // An unfinished local part is still in `code`, and `work` takes it.
        send.send((index, batch)).unwrap();
        drop(send);
        work(&mut code);
        Ok::<_, String>(())
    })?;
    let mut parts = parts.into_inner().unwrap();
    parts.sort_unstable_by_key(|p| p.0);
    Ok(parts.into_iter().map(|p| p.1).collect())
}
