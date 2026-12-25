use super::*;

#[derive(Clone, Default)]
pub(super) struct SpillFrame {
    /// In original slot order, starting at one. Zero breaks copy cycles.
    pub(super) values: Vec<VReg>,
    /// Only these incoming operands can change when slots are renumbered.
    pub(super) sources: Vec<usize>,
    /// One entry per frame read or write, including cycle saves.
    pub(super) accesses: Vec<FrameSlot>,
}

impl SpillFrame {
    pub(super) const fn slots(&self) -> usize {
        self.values.len() + 1
    }
}

/// A function whose moves use the frame needs a slot, if only for slot zero,
/// which breaks a cycle of copies. Slots are numbered within a function and a
/// move stays within one, so each function is sized by its own.
pub(super) fn function_spill_slots<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    states: &States<R>,
    transitions: &[Transition<R>],
    frames: &[SpillFrame],
    edge_moves: &[EdgeMoves<R>],
) -> Result<Vec<u32>, String> {
    let mut frame = vec![None; function_count(code)];
    note_points(code, liveness, states, &mut frame);
    note_transitions(code, liveness, transitions, &mut frame)?;
    for (last, spills) in frame.iter_mut().zip(frames) {
        let operand = spills.accesses.iter().map(|slot| slot.number()).max();
        *last = (*last).max(operand);
    }
    for edge in edge_moves {
        note_moves(&mut frame, code.blocks[edge.from].owner, &edge.moves);
    }
    frame
        .into_iter()
        .map(|last| {
            last.map_or(Ok(0), |slot| {
                slot.checked_add(1)
                    .ok_or_else(|| "spill frame exceeds 4G slots".to_owned())
            })
        })
        .collect()
}

/// A value is written to its slot even if nothing reads that slot back. The
/// value must not land on whatever lies past the spills.
pub(super) fn widen_for_stores<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    stores: &[Store<R>],
    spill_slots: &mut [u32],
) -> Result<(), String> {
    for &Store {
        at: point,
        slot: SpillSlot(slot),
        ..
    } in stores
    {
        let owner = owner_at(code, liveness, point)
            .ok_or_else(|| "spill store has no owning function".to_owned())?;
        let needed = slot
            .checked_add(1)
            .ok_or_else(|| "spill frame exceeds 4G slots".to_owned())?;
        let slots = &mut spill_slots[owner.index()];
        *slots = (*slots).max(needed);
    }
    Ok(())
}

pub(super) fn owner_at<R>(code: &Code<R>, liveness: &Liveness, point: Point) -> Option<FunctionId> {
    let block = *liveness.point_blocks.get(point.index())?;
    Some(code.blocks[block].owner)
}

/// Every transition uses its endpoints. The only extra slot a plan can
/// need is slot zero to break a cycle. Any spill already covers that slot,
/// and register-only cycles can use the target's scratch register.
pub(super) fn note_transitions<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    transitions: &[Transition<R>],
    frame: &mut [Option<u32>],
) -> Result<(), String> {
    for group in transitions.chunk_by(|a, b| a.at == b.at) {
        let owner = owner_at(code, liveness, group[0].at)
            .ok_or_else(|| "transition has no owning function".to_owned())?;
        for transition in group {
            frame_note(frame, owner, place(transition.from));
            frame_note(frame, owner, place(transition.to));
        }
        if code.copy_scratch.is_none() && frame[owner.index()].is_none() && group.len() > 1 {
            let copies: Vec<_> = group
                .iter()
                .map(|t| Move::between(place(t.from), place(t.to)))
                .collect();
            let plan = parallel_copy::plan(&copies, Some(code.temporary(&copies)))?;
            note_moves(frame, owner, plan.moves());
        }
    }
    Ok(())
}

pub(super) fn note_points<R: Register>(
    code: &Code<R>,
    liveness: &Liveness,
    states: &States<R>,
    frame: &mut [Option<u32>],
) {
    // Every spill after entry starts with a transition or a store.
    for layout in &liveness.blocks {
        let owner = code.blocks[layout.block].owner;
        let entry = states
            .at(liveness, layout.entry.index())
            .expect("allocated entry");
        for &location in entry.locations {
            frame_note(frame, owner, place(location));
        }
    }
}

pub(super) fn note_moves<R: Register>(
    frame: &mut [Option<u32>],
    owner: FunctionId,
    moves: &[Move<R>],
) {
    for movement in moves {
        let source = movement.source;
        frame_note(frame, owner, source);
        frame_note(frame, owner, movement.destination);
    }
}

pub(super) fn frame_note<R: Copy>(frame: &mut [Option<u32>], owner: FunctionId, place: Place<R>) {
    if let Place::Frame(slot) = place {
        let last = &mut frame[owner.index()];
        *last = (*last).max(Some(slot.number()));
    }
}
