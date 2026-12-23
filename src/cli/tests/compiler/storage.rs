//! Check selected storage and transitive effects independently of CLI formatting.

use std::path::Path;

use crate::support;
use barb::{ReadApart, ReadPlace};
use faun_machine::ir::{MemoryEffect, Report, StorageSite};

fn report(name: &str) -> Report {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/report/{name}.fn"));
    support::storage_report(&path)
}

#[test]
fn reading_borrows_without_allocating_but_arbitrary_precision_addition_can_allocate() {
    let reuse = report("reuse");
    let total = reuse.function("total").unwrap();
    assert!(total.borrows_parameter(0));
    assert!(!total.has_effect(MemoryEffect::Heap));
    assert!(!total.has_effect(MemoryEffect::Host));

    let tree = report("tree");
    let size = tree.function("size").unwrap();
    assert!(size.borrows_parameter(0));
    assert!(size.has_effect(MemoryEffect::Heap));
    assert_eq!(size.site_count(StorageSite::Region), 0);
}

#[test]
fn caller_inherits_effects_but_only_the_builder_has_a_reuse_site() {
    let report = report("reuse");
    let bump = report.function("bump").unwrap();
    assert_eq!(bump.site_count(StorageSite::ReuseCell), 1);
    assert!(bump.has_effect(MemoryEffect::Heap));

    let main = report.function("main!").unwrap();
    assert_eq!(main.site_count(StorageSite::ReuseCell), 0);
    assert!(main.has_effect(MemoryEffect::ReuseCell));
    assert!(main.has_effect(MemoryEffect::Host));
}

#[test]
fn only_an_unshared_loop_can_skip_the_replacement_check() {
    let unique = report("unique");
    let proven = unique.function("main!").unwrap();
    assert_eq!(proven.site_count(StorageSite::ReplaceUnique), 1);
    assert_eq!(proven.site_count(StorageSite::Replace), 0);
    assert!(proven.has_effect(MemoryEffect::CopyEntry));
    assert!(!proven.has_effect(MemoryEffect::CopyShared));

    let shared = report("shared");
    let checked = shared.function("main!").unwrap();
    assert_eq!(checked.site_count(StorageSite::ReplaceUnique), 0);
    assert_eq!(checked.site_count(StorageSite::Replace), 1);
    assert!(checked.has_effect(MemoryEffect::CopyShared));
}

#[test]
fn a_mapping_step_may_call_a_scalar_helper_in_a_branch() {
    let scalar = report("grown");
    let mapped = scalar.function("List.map.forward").unwrap();
    assert_eq!(mapped.site_count(StorageSite::Map), 1);

    let text = report("grown-text");
    let rebuilt = text.function("List.map.forward").unwrap();
    assert_eq!(rebuilt.site_count(StorageSite::Map), 0);
}

#[test]
fn a_read_fills_after_the_list_its_bytes_are_joined_to() {
    let reads = report("reads");
    assert_eq!(reads.read_places("gather!"), [ReadPlace::AfterList]);
    assert_eq!(reads.read_places("receive!"), [ReadPlace::AfterList]);
    assert_eq!(
        reads.read_places("count!"),
        [ReadPlace::Apart(ReadApart::Unjoined)]
    );
}
