use super::*;

impl<R: Register> Allocator<'_, R> {
    #[expect(
        clippy::too_many_lines,
        reason = "parameter and live-through transfers form one edge copy set"
    )]
    pub(super) fn plan_edges(&mut self, spills: &spills::Spills) -> Result<(), String> {
        for layout in &self.liveness.blocks {
            let terminator = self.code.blocks[layout.block].terminator;
            for (target, args) in edges(terminator) {
                let target_layout = &self.liveness.blocks[target.index()];
                let params = self.code.blocks[target].params;
                let parameters = &self.code.block_params[params.range()];
                let mut copies: Vec<_> = self.code.operands[args.range()]
                    .iter()
                    .zip(parameters)
                    .map(|(&source, &destination)| {
                        Ok(Move::between(
                            place(self.location(layout.terminator, source)?),
                            place(self.location(target_layout.entry, destination)?),
                        ))
                    })
                    .collect::<Result<_, String>>()?;
                let mut distinct = parallel_copy::Distinct::default();
                // Blocks are allocated independently, so they may place a
                // dominating value differently although it is not a parameter.
                let leaving = self.state(layout.terminator).expect("allocated exit");
                let entering = self.state(target_layout.entry).expect("allocated entry");
                for (value, to) in entering.values() {
                    if parameters.contains(&value) {
                        continue;
                    }
                    let from = leaving.location(value).ok_or_else(|| {
                        format!("edge does not carry live-through v{}", value.index())
                    })?;
                    if from == to {
                        continue;
                    }
                    // No move is needed into a slot that already contains the
                    // value.
                    if matches!(from, Location::Register(_))
                        && matches!(to, Location::Spill(slot) if self.value_spills[value.index()] == Some(slot))
                        && spills.is_already_stored(layout.block, value)
                    {
                        continue;
                    }
                    let copy = Move::between(place(from), place(to));
                    if distinct.new_copy(&copies, copy) {
                        copies.push(copy);
                    }
                }
                let plan = parallel_copy::plan(&copies, Some(self.code.temporary(&copies)))?;
                self.edge_moves.push(EdgeMoves {
                    from: layout.block,
                    target,
                    moves: plan.into_moves(),
                });
            }
        }
        Ok(())
    }
}
