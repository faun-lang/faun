//! Narrow, same-thread terrain fixture on the existing target-owned effect.
use crate::terrain::{image, Pick, Terrain, CHUNK, CHUNKS};
use crate::Sdl;
use std::{cell::RefCell, path::Path, rc::Rc};

thread_local! {
    static SESSION: RefCell<Option<Session>> = const { RefCell::new(None) };
}

struct Session {
    terrain: Terrain,
    chunks: Vec<u8>,
    pick: Option<(u64, Pick)>,
    captures: [Option<u64>; 3],
}

pub(crate) fn active() -> bool {
    SESSION.with(|cell| cell.try_borrow().map_or(true, |s| s.is_some()))
}

pub(crate) fn call(packet: &[u8]) -> Result<u64, String> {
    SESSION.with(|cell| {
        let mut state = cell
            .try_borrow_mut()
            .map_err(|_| "reentrant terrain effect")?;
        match packet {
            [b'o', b'N', b'G', b'T', b'1', chunks @ ..]
                if state.is_none() && chunks.len() == CHUNK * usize::from(CHUNKS) =>
            {
                let dir = std::env::var_os("FAUN_NOGFX_TERRAIN_SHADERS")
                    .ok_or("missing terrain shader directory")?;
                let terrain = Terrain::new(Rc::new(Sdl::load()?), Path::new(&dir))?;
                *state = Some(Session {
                    terrain,
                    chunks: chunks.to_vec(),
                    pick: None,
                    captures: [None; 3],
                });
                Ok(1)
            }
            [b'a'] => {
                *state = None;
                Ok(1)
            }
            [b'q'] => {
                let session = state.take().ok_or("no open terrain session")?;
                session.finish()
            }
            _ => {
                let result = state
                    .as_mut()
                    .ok_or("no open terrain session")?
                    .dispatch(packet);
                if result.is_err() {
                    *state = None; // Actual adapter failure is not a retryable rejection.
                }
                result
            }
        }
    })
}

impl Session {
    fn dispatch(&mut self, packet: &[u8]) -> Result<u64, String> {
        match packet {
            [b'f'] => {
                let [a, b, reusable, staging] = self.terrain.feedback();
                let free = self.pick.is_none() && !self.terrain.full();
                Ok(u64::from_le_bytes([
                    a,
                    b,
                    reusable,
                    staging,
                    u8::from(free),
                    0,
                    0,
                    0,
                ]))
            }
            [b's', capture, repeats, frame @ ..] => self.submit(*capture, *repeats, frame),
            [b'i', ticket, plan @ ..] => self.issue(*ticket, plan),
            [b'g', serial] if *serial != 0 && u64::from(*serial) <= self.terrain.gpu.submitted => {
                let serial = u64::from(*serial);
                self.terrain.gpu.poll_through(serial);
                let reached = self.terrain.gpu.completed >= serial;
                self.terrain.stats.gates += u32::from(reached);
                Ok(u64::from(reached))
            }
            [b'r', serial] => self.readback(u64::from(*serial)),
            [b'c', capture] => self.image(*capture),
            _ => Err("invalid terrain session command".into()),
        }
    }

    fn submit(&mut self, capture: u8, repeats: u8, mut packet: &[u8]) -> Result<u64, String> {
        let frame = Terrain::decode_frame(&mut packet)?;
        let capture_index = usize::from(capture);
        let render = capture != 255;
        if !packet.is_empty()
            || render
                && (capture_index >= self.captures.len()
                    || self.captures[capture_index].is_some()
                    || !(1..=97).contains(&repeats))
            || !render && (repeats != 0 || frame.upload.is_none())
        {
            return Err("invalid terrain submission envelope".into());
        }
        if !self.terrain.can_apply(&frame, render) {
            return Ok(0);
        }
        self.terrain.apply(&frame, &self.chunks)?;
        if render {
            let serial = self
                .terrain
                .render(&frame, capture_index, u32::from(repeats))?;
            self.captures[capture_index] = Some(serial);
        }
        Ok(self.terrain.gpu.submitted)
    }

    fn issue(&mut self, ticket: u8, mut packet: &[u8]) -> Result<u64, String> {
        let pick = self.terrain.decode_pick(&mut packet, ticket)?;
        if !packet.is_empty() {
            return Err("trailing pick bytes".into());
        }
        let Some(pick) = pick else { return Ok(0) };
        if self.pick.is_some() || self.terrain.full() {
            return Ok(0);
        }
        let serial = self.terrain.issue(&pick)?;
        self.pick = Some((serial, pick));
        Ok(serial)
    }

    fn readback(&mut self, serial: u64) -> Result<u64, String> {
        let Some((current, pick)) = self.pick.as_ref() else {
            return Ok(0);
        };
        if *current != serial || self.terrain.gpu.completed < serial {
            return Ok(0);
        }
        let (revision, height) = self.terrain.answer(pick, serial, &self.chunks)?;
        let result = u64::from(revision)
            | (u64::from(height) << 32)
            | (u64::from(pick.chunk) << 40)
            | (u64::from(pick.stamp.ticket) << 48);
        self.pick = None;
        Ok(result)
    }

    fn image(&self, capture: u8) -> Result<u64, String> {
        let i = usize::from(capture);
        let serial = self
            .captures
            .get(i)
            .copied()
            .flatten()
            .ok_or("missing captured frame")?;
        if serial > self.terrain.gpu.completed {
            return Err("cannot read unfinished terrain capture".into());
        }
        let pair = [[Some(0), Some(1)], [Some(1), None], [Some(1), Some(2)]][i];
        image(
            &self.terrain.gpu,
            self.terrain.captures[i],
            &self.chunks,
            pair,
        )
    }

    fn finish(self) -> Result<u64, String> {
        let gpu = &self.terrain.gpu;
        if self.pick.is_some() || gpu.submitted != gpu.completed || self.captures.contains(&None) {
            return Err("finished terrain with work or captures outstanding".into());
        }
        let stats = &self.terrain.stats;
        Ok(gpu.submitted
            | u64::from(stats.copies) << 8
            | u64::from(stats.bindings) << 16
            | u64::from(stats.gates) << 24)
    }
}
