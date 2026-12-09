use std::collections::BTreeMap;

use barb::{CtorId, Facts, Program, TypeShape};

use super::families::{self, Family, SiteLabel};
use super::{Storage, StoredList, switches};
use crate::ir::lower::byte_stored;

#[derive(Default)]
pub(in crate::ir) struct StoredLists {
    choices: BTreeMap<(CtorId, usize), Result<Choice, Refused>>,
    any: bool,
}

struct Choice {
    max: u64,
    exact: Option<u64>,
    site: SiteLabel,
}

struct Refused {
    reason: &'static str,
    at: SiteLabel,
}

impl Choice {
    fn form(&self) -> Option<StoredList> {
        StoredList::bounded(self.max, self.exact == Some(self.max))
    }
}

impl StoredLists {
    pub(in crate::ir) fn choose(
        program: &Program,
        facts: &Facts,
        carries: &[Storage],
        word_bits: u16,
        length_limit: Option<u64>,
    ) -> Self {
        if !switches::BOUNDED_TEXT || word_bits != 64 {
            return Self::default();
        }
        let stores = families::evidence(program, facts, length_limit);
        let mut choices = BTreeMap::new();
        for family in stores.families {
            for &position in &family.positions {
                if !byte_stored(
                    program,
                    facts,
                    carries,
                    program.fields(position.0)[position.1],
                ) {
                    continue;
                }
                let choice = decide(
                    &family,
                    stores.constants.get(&position),
                    has_slot(program, carries, position),
                );
                add_choice(&mut choices, position, choice);
            }
        }
        let any = choices
            .values()
            .any(|choice| choice.as_ref().is_ok_and(|choice| choice.form().is_some()));
        Self { choices, any }
    }

    pub(in crate::ir) fn field(&self, ctor: CtorId, at: usize) -> Option<StoredList> {
        let choice = self.choices.get(&(ctor, at))?.as_ref().ok()?;
        choice.form()
    }

    pub(in crate::ir) fn stores_in(&self, ctor: CtorId) -> bool {
        self.choices
            .range((ctor, 0)..=(ctor, usize::MAX))
            .any(|(&(ctor, at), _)| self.field(ctor, at).is_some())
    }

    pub(in crate::ir) const fn has_bounded(&self) -> bool {
        self.any
    }

    pub(in crate::ir) fn describe(&self, program: &Program) -> Vec<String> {
        self.choices
            .iter()
            .map(|(&(id, at), choice)| {
                let ctor = program.ctor(id);
                let owner = program.name(program.type_(ctor.owner).name);
                let field = program.field_name(id, at).map_or_else(
                    || format!("{} field {}", program.name(ctor.name), at + 1),
                    str::to_owned,
                );
                let (layout, site) = match choice {
                    Ok(choice) => {
                        let max = choice.max;
                        let layout = self.field(id, at).map_or_else(
                            || format!("slice, store reaches length {max}"),
                            |form| format!("bounded, {} bytes, length at most {max}", form.bytes()),
                        );
                        (layout, &choice.site)
                    }
                    Err(refused) => (format!("slice, {}", refused.reason), &refused.at),
                };
                let where_ = site.location.as_deref().unwrap_or(&site.function);
                format!("{owner}.{field}: {layout} ({where_})")
            })
            .collect()
    }
}

fn decide(family: &Family, constant: Option<&SiteLabel>, slot: bool) -> Result<Choice, Refused> {
    let bound = family.bounds.as_ref().map_err(|at| Refused {
        reason: "store has no supported length proof",
        at: at.clone(),
    })?;
    if let Some(at) = constant {
        return Err(Refused {
            reason: "constant holder uses the static slice layout",
            at: at.clone(),
        });
    }
    if bound.max <= 15 && !slot {
        return Err(Refused {
            reason: "carrier uses the flattened value layout",
            at: bound.at.clone(),
        });
    }
    Ok(Choice {
        max: bound.max,
        exact: family.fixed.as_ref().ok().copied(),
        site: bound.at.clone(),
    })
}

fn has_slot(program: &Program, carries: &[Storage], (ctor, at): (CtorId, usize)) -> bool {
    let ty = program.ctor(ctor).owner;
    matches!(carries[ty.index()], Storage::Cell(_))
        || matches!(barb::type_shape(program, ty), TypeShape::Sequence { recursive, .. }
            if recursive != at)
}

fn add_choice(
    choices: &mut BTreeMap<(CtorId, usize), Result<Choice, Refused>>,
    position: (CtorId, usize),
    choice: Result<Choice, Refused>,
) {
    let std::collections::btree_map::Entry::Occupied(mut entry) = choices.entry(position) else {
        choices.insert(position, choice);
        return;
    };
    let Ok(prior) = entry.get_mut() else { return };
    match choice {
        Err(_) => {
            let _ = entry.insert(choice);
        }
        Ok(current) => {
            if prior.exact != current.exact {
                prior.exact = None;
            }
            if current.max > prior.max {
                prior.max = current.max;
                prior.site = current.site;
            }
        }
    }
}
