//! Selection over paths from the two registered endpoints and the supplied DELTA.
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn admit_rules<K: Ord>(delta: &BTreeSet<K>, rules: &[K]) -> (ok: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
            vstd::std_specs::btree::btree_set_inv(delta),
    ensures ok == (forall|i: int| 0 <= i < rules.len() ==> delta@.contains(#[trigger] rules@[i])),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut i = 0;
    while i < rules.len()
        invariant vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(), vstd::std_specs::btree::btree_set_inv(delta), i <= rules.len(),
            forall|j: int| 0 <= j < i ==> delta@.contains(#[trigger] rules@[j]),
        decreases rules.len() - i,
    {
        if !delta.contains(&rules[i]) { return false; }
        i += 1;
    }
    true
}

pub fn schema_paths<K: Ord + Copy>(
    old_path: K, new_path: K, before: u64, after: u64,
) -> (paths: BTreeSet<K>)
    requires vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
    ensures vstd::std_specs::btree::btree_set_inv(&paths),
        paths@ == if before == after { Set::empty() } else { set![old_path, new_path] },
{
    let mut paths = BTreeSet::new();
    if before != after {
        paths.insert(old_path);
        paths.insert(new_path);
    }
    paths
}

pub fn migration_applies(
    before: u64, after: u64, from: Option<u64>, to: Option<u64>, has_test: bool,
) -> (applies: bool)
    ensures applies == (from == Some(before) && to == Some(after) && has_test),
{
    matches!(from, Some(version) if version == before)
        && matches!(to, Some(version) if version == after) && has_test
}

/// Only compare normalized values when both records still name the same file.
pub(crate) fn stability_changed<T, F: FnOnce(T, T) -> bool>(
    before: Option<(&str, T)>, after: Option<(&str, T)>, equal: F,
) -> (changed: bool)
    requires forall|p: &str, q: &str, a: T, b: T| before == Some((p, a)) && after == Some((q, b))
        && p@ == q@ ==> equal.requires((a,b)),
    ensures match (before, after) {
        (None, None) => !changed,
        (Some((p, a)), Some((q, b))) =>
            if p@ == q@ { equal.ensures((a,b), !changed) } else { changed },
        _ => changed,
    },
{
    match (before, after) {
        (None, None) => false,
        (Some((p, a)), Some((q, b))) => p != q || !equal(a,b),
        _ => true,
    }
}

/// A file-shaped edge from a workflow alone must keep its workflow reference.
pub(crate) fn file_source<T, F: Fn(usize) -> bool>(record: Option<T>, declared: F) -> (out: Option<T>)
    requires record is Some ==> declared.requires((0usize,)) && declared.requires((1usize,)),
    ensures match record {
        None => out == None,
        Some(value) => (declared.ensures((0usize,), true) && out == Some(value))
            || (declared.ensures((0usize,), false) &&
                ((declared.ensures((1usize,), true) && out == Some(value))
                || (declared.ensures((1usize,), false) && out == None))),
    },
{
    let value = record?;
    if declared(0) || declared(1) { Some(value) } else { None }
}

pub fn stability_paths<K: Ord + Copy>(
    delta: &BTreeSet<K>, declared: &[K], registry: K, record_changed: bool,
) -> (paths: BTreeSet<K>)
    requires vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
            vstd::std_specs::btree::btree_set_inv(delta),
    ensures vstd::std_specs::btree::btree_set_inv(&paths),
        forall|k: K| #[trigger] paths@.contains(k) ==
        ((delta@.contains(k) && declared@.contains(k)) || (record_changed && k == registry)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut paths = BTreeSet::new();
    let mut i = 0;
    while i < declared.len()
        invariant vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(), vstd::std_specs::btree::btree_set_inv(delta), vstd::std_specs::btree::btree_set_inv(&paths), i <= declared.len(),
            forall|k: K| #[trigger] paths@.contains(k) ==
                (delta@.contains(k) && exists|j: int| 0 <= j < i && #[trigger] declared@[j] == k),
        decreases declared.len() - i,
    {
        let p = declared[i];
        if delta.contains(&p) { paths.insert(p); }
        i += 1;
    }
    if record_changed { paths.insert(registry); }
    paths
}

pub fn integration_required<K: Ord + Copy>(
    paths: &mut BTreeSet<K>, base: bool, candidate: bool, rules: &[K],
) -> (required: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(),
            vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
            vstd::std_specs::btree::btree_set_inv(old(paths)),
    ensures vstd::std_specs::btree::btree_set_inv(final(paths)),
        final(paths)@ == if base || candidate { old(paths)@.union(rules@.to_set()) } else { old(paths)@ },
        required == !final(paths)@.is_empty(),
{
    if base || candidate {
        let mut i = 0;
        while i < rules.len()
            invariant vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(), vstd::std_specs::btree::btree_set_inv(paths), i <= rules.len(),
                forall|k: K| #[trigger] paths@.contains(k) ==
                    (old(paths)@.contains(k) || exists|j: int| 0 <= j < i && #[trigger] rules@[j] == k),
            decreases rules.len() - i,
        {
            paths.insert(rules[i]);
            i += 1;
        }
        assert(paths@ =~= old(paths)@.union(rules@.to_set()));
    }
    !paths.is_empty()
}

}
