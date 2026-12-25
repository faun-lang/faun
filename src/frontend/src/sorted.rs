//! Writes hash tables in the order of their keys, so that the same state always
//! gives the same bytes in a snapshot. The tables are read back as ordinary
//! hash tables.

use serde::{Serialize, Serializer};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub(crate) fn map<K: Ord + Serialize, V: Serialize, H, S: Serializer>(
    map: &HashMap<K, V, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    map.iter().collect::<BTreeMap<_, _>>().serialize(serializer)
}

/// Writes a map of maps, each in the order of its keys.
pub(crate) fn maps<K: Ord + Serialize, J: Ord + Serialize, V: Serialize, H, I, S: Serializer>(
    maps: &HashMap<K, HashMap<J, V, I>, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    maps.iter()
        .map(|(key, map)| (key, map.iter().collect::<BTreeMap<_, _>>()))
        .collect::<BTreeMap<_, _>>()
        .serialize(serializer)
}

pub(crate) fn set<K: Ord + Serialize, H, S: Serializer>(
    set: &HashSet<K, H>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    set.iter().collect::<BTreeSet<_>>().serialize(serializer)
}
