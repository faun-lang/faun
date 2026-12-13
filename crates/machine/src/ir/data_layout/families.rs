//! Assess possible list representations against machine storage and usage.
use std::fmt::{self, Display, Formatter};

use barb::TypeId;

use barb::list_flow::{Family, SiteLabel};

#[derive(Clone, Copy, Debug)]
enum Form {
    Unique,
    Slices,
    Bounded,
    Fixed,
    Interned,
}

impl Form {
    const ALL: [Self; 5] = [
        Self::Unique,
        Self::Slices,
        Self::Bounded,
        Self::Fixed,
        Self::Interned,
    ];

    const fn name(self) -> &'static str {
        match self {
            Self::Unique => "Unique",
            Self::Slices => "Slices of one source",
            Self::Bounded => "Bounded",
            Self::Fixed => "Fixed",
            Self::Interned => "Interned",
        }
    }
}

#[derive(Debug)]
struct Outcome {
    form: Form,
    rejected: Option<Rejection>,
}

#[derive(Debug)]
struct Rejection {
    reason: &'static str,
    site: Option<SiteLabel>,
}

#[derive(Debug)]
pub(super) struct ShownFamily {
    family: Family,
    activity: Activity,
    outcomes: Vec<Outcome>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct BufferFacts {
    pub stride: Option<u64>,
    pub claim: Option<SiteLabel>,
    pub indexed: Option<SiteLabel>,
    pub grown: Option<SiteLabel>,
}

#[derive(Debug)]
struct Activity {
    stride: Option<u64>,
    claim: Option<SiteLabel>,
    indexed: Option<SiteLabel>,
    grown: Option<SiteLabel>,
}

impl Activity {
    fn gather(family: &Family, facts: &impl Fn(TypeId) -> BufferFacts) -> Self {
        let stride = family.stored_types.iter().try_fold(0, |largest, &ty| {
            facts(ty).stride.map(|seen| seen.max(largest))
        });
        let mut activity = Self {
            stride,
            claim: None,
            indexed: family.indexed.clone(),
            grown: family.grown.clone(),
        };
        for &ty in &family.types {
            let seen = facts(ty);
            activity.claim = activity.claim.or(seen.claim);
            activity.indexed = activity.indexed.or(seen.indexed);
            activity.grown = activity.grown.or(seen.grown);
        }
        activity
    }
}

pub(super) fn assess(
    families: Vec<Family>,
    facts: &impl Fn(TypeId) -> BufferFacts,
    word_bits: u16,
) -> Vec<ShownFamily> {
    let budget = if word_bits == 16 {
        0
    } else {
        u64::from(word_bits / 4)
    };
    families
        .into_iter()
        .map(|family| {
            let activity = Activity::gather(&family, facts);
            let outcomes = Form::ALL
                .into_iter()
                .map(|form| Outcome {
                    form,
                    rejected: assess_form(&family, &activity, form, budget).err(),
                })
                .collect();
            ShownFamily {
                family,
                activity,
                outcomes,
            }
        })
        .collect()
}

fn assess_form(
    family: &Family,
    activity: &Activity,
    form: Form,
    budget: u64,
) -> Result<(), Rejection> {
    match form {
        Form::Unique => unique(family, activity),
        Form::Slices => {
            if !family.one_element_place {
                return Err(Rejection {
                    reason: "the slices do not have one outer list to hold their source",
                    site: family.joined.clone().or_else(|| family.first_store.clone()),
                });
            }
            family
                .same_source
                .as_ref()
                .map_err(|site| rejected("one shared source was not proved", site))?;
            if let Some(site) = &activity.grown {
                return Err(rejected("the list may grow", site));
            }
            Ok(())
        }
        Form::Bounded => fits(family, activity, budget),
        Form::Fixed => {
            family
                .fixed
                .as_ref()
                .map_err(|site| rejected("stored lengths are not always equal", site))?;
            fits(family, activity, budget)
        }
        Form::Interned => family
            .constants
            .as_ref()
            .map(|_| ())
            .map_err(|site| rejected("a stored value is not a known constant", site)),
    }
}

fn unique(family: &Family, activity: &Activity) -> Result<(), Rejection> {
    if let Some(site) = &activity.claim {
        return Err(rejected(
            "a second claim to this buffer type may reach the family",
            site,
        ));
    }
    if let Some(site) = &family.peeled {
        return Err(rejected("the list is peeled from the front", site));
    }
    if let Some(site) = &family.opaque {
        return Err(rejected(
            "ownership could not be proved for every stored value",
            site,
        ));
    }
    if family.element_places || activity.stride.is_none() {
        return Err(Rejection {
            reason: "ownership could not be proved for every stored value",
            site: family.first_store.clone(),
        });
    }
    Ok(())
}

fn fits(family: &Family, activity: &Activity, budget: u64) -> Result<(), Rejection> {
    let length = family
        .bounds
        .as_ref()
        .map_err(|site| rejected("no upper bound on stored length", site))?;
    if length.max > 254 {
        return Err(rejected(
            "the length bound exceeds 254 elements",
            &length.at,
        ));
    }
    let Some(stride) = activity.stride else {
        return Err(rejected("element size is unknown", &length.at));
    };
    if length.max.saturating_mul(stride) > budget {
        return Err(rejected(
            "the bounded payload exceeds the inline byte budget",
            &length.at,
        ));
    }
    Ok(())
}

fn rejected(reason: &'static str, site: &SiteLabel) -> Rejection {
    Rejection {
        reason,
        site: Some(site.clone()),
    }
}

impl Display for ShownFamily {
    fn fmt(&self, out: &mut Formatter<'_>) -> fmt::Result {
        let family = &self.family;
        writeln!(out, "  Places: {}", family.places.join(", "))?;
        if let Some(site) = &family.joined {
            writeln!(out, "  First join: {site}")?;
        }
        write_facts(out, family, &self.activity)?;
        for outcome in &self.outcomes {
            write!(out, "  {}: ", outcome.form.name())?;
            if let Some(rejected) = &outcome.rejected {
                write!(out, "skipped — {}", rejected.reason)?;
                if let Some(site) = &rejected.site {
                    write!(out, " ({site})")?;
                }
                writeln!(out)?;
            } else {
                writeln!(out, "eligible")?;
            }
        }
        Ok(())
    }
}

fn write_facts(out: &mut Formatter<'_>, family: &Family, activity: &Activity) -> fmt::Result {
    if let Ok(length) = family.fixed {
        writeln!(out, "  Stored length: always {length}")?;
    } else if let Ok(length) = &family.bounds {
        writeln!(out, "  Stored length: at most {}", length.max)?;
    } else {
        writeln!(out, "  Stored length: no bound known")?;
    }
    if let Ok(constants) = family.constants {
        writeln!(out, "  Distinct constants: {constants}")?;
    }
    if let Some(site) = &activity.claim {
        writeln!(out, "  A second claim may reach here: {site}")?;
    }
    if let Some(site) = &family.peeled {
        writeln!(out, "  Peeled from the front: {site}")?;
    }
    if let Some(site) = &activity.indexed {
        writeln!(out, "  Read or written by index: {site}")?;
    }
    if let Some(site) = &activity.grown {
        writeln!(out, "  May grow: {site}")?;
    }
    Ok(())
}
