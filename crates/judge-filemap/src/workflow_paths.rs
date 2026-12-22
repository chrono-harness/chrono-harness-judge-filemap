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

/// Retain each matching declaration's original pointer in registry order.
pub(crate) fn migration_rows(
    before: u64, after: u64, rows: &[(usize, Option<u64>, Option<u64>, bool)],
) -> (indices: Vec<usize>)
    ensures indices@ == rows@.filter(|r: (usize, Option<u64>, Option<u64>, bool)|
        r.1 == Some(before) && r.2 == Some(after) && r.3)
        .map_values(|r: (usize, Option<u64>, Option<u64>, bool)| r.0),
{
    let mut indices = Vec::new();
    for i in 0..rows.len()
        invariant indices@ == rows@.take(i as int).filter(|r: (usize, Option<u64>, Option<u64>, bool)|
            r.1 == Some(before) && r.2 == Some(after) && r.3)
            .map_values(|r: (usize, Option<u64>, Option<u64>, bool)| r.0),
    {
        let row = rows[i];
        if migration_applies(before, after, row.1, row.2, row.3) {
            indices.push(row.0);
        }
        proof {
            let prefix = rows@.take(i as int);
            assert(rows@.take(i as int + 1) =~= prefix.push(row));
            prefix.lemma_filter_push(row, |r: (usize, Option<u64>, Option<u64>, bool)|
                r.1 == Some(before) && r.2 == Some(after) && r.3);
        }
    }
    assert(rows@.take(rows.len() as int) =~= rows@);
    indices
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

/// A declaration belongs to one physical file and must match the whole edge.
pub(crate) fn declares_edge(rows: &[(&str, &str, &str)], path: &str, kind: &str, target: &str)
    -> (found: bool)
    ensures found == (exists|i: int| 0 <= i < rows.len() &&
        (#[trigger] rows@[i]).0@ == path@ && rows@[i].1@ == kind@ && rows@[i].2@ == target@),
{
    for i in 0..rows.len()
        invariant forall|j: int| 0 <= j < i ==> !((#[trigger] rows@[j]).0@ == path@
            && rows@[j].1@ == kind@ && rows@[j].2@ == target@),
    {
        let (p, k, t) = rows[i];
        if p == path && k == kind && t == target {
            assert(rows@[i as int] == (p,k,t));
            return true;
        }
    }
    false
}

/// A file-shaped edge from a workflow alone must keep its workflow reference.
pub(crate) fn file_source<T: Copy, F: Fn(usize, T) -> bool>(record: Option<T>, declared: F) -> (out: Option<T>)
    requires record matches Some(p) ==> declared.requires((0usize,p)) && declared.requires((1usize,p)),
    ensures match record {
        None => out == None,
        Some(value) => (declared.ensures((0usize,value), true) && out == Some(value))
            || (declared.ensures((0usize,value), false) &&
                ((declared.ensures((1usize,value), true) && out == Some(value))
                || (declared.ensures((1usize,value), false) && out == None))),
    },
{
    let value = record?;
    if declared(0, value) || declared(1, value) { Some(value) } else { None }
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

/// Skip a declaration with no trigger. Otherwise keep all earlier paths as
/// well as every path contributed by this declaration.
pub(crate) fn include_paths<K: Ord + Copy>(triggers: &mut BTreeSet<K>, paths: &BTreeSet<K>)
    -> (include: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
        vstd::std_specs::btree::btree_set_inv(old(triggers)),
        vstd::std_specs::btree::btree_set_wf(paths),
    ensures vstd::std_specs::btree::btree_set_inv(final(triggers)),
        final(triggers)@ == old(triggers)@.union(paths@),
        include == !paths@.is_empty(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut iter = paths.iter();
    let ghost original = vstd::std_specs::iter::IteratorSpec::remaining(&iter);
    loop
        invariant vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
            vstd::std_specs::btree::btree_set_inv(triggers),
            original.unref().to_set() == paths@,
            triggers@.union(vstd::std_specs::iter::IteratorSpec::remaining(&iter).unref().to_set())
                == old(triggers)@.union(paths@),
        ensures triggers@ == old(triggers)@.union(paths@),
            vstd::std_specs::btree::btree_set_inv(triggers),
        decreases vstd::std_specs::iter::IteratorSpec::remaining(&iter).len(),
    {
        let ghost rest = vstd::std_specs::iter::IteratorSpec::remaining(&iter);
        match iter.next() {
            Some(path) => {
                triggers.insert(*path);
                proof {
                    let tail = vstd::std_specs::iter::IteratorSpec::remaining(&iter);
                    assert(rest.unref().to_set() =~= tail.unref().to_set().insert(*path)) by {
                        assert(rest.unref() =~= seq![*path] + tail.unref());
                        assert(rest.unref()[0] == *path);
                        assert(rest.unref().to_set().contains(*path));
                        assert forall|k: K| rest.unref().contains(k) implies
                            k == *path || tail.unref().contains(k) by {
                            let i = choose|i:int| 0 <= i < rest.len() && rest.unref()[i] == k;
                            if i > 0 { assert(tail.unref()[i-1] == k); }
                        }
                        assert forall|k: K| tail.unref().contains(k) implies rest.unref().contains(k) by {
                            let i = choose|i:int| 0 <= i < tail.len() && tail.unref()[i] == k;
                            assert(rest.unref()[i+1] == k);
                        }
                    }
                }
            }
            None => {
                assert(rest.unref().to_set() =~= Set::<K>::empty());
                assert(triggers@ =~= old(triggers)@.union(paths@));
                break;
            }
        }
    }
    !paths.is_empty()
}

pub(crate) fn integration_pair<K: Ord + Copy, T>(
    triggers: &mut BTreeSet<K>, base: bool, candidate: bool, rules: &[K], endpoints: [T; 2],
) -> (selected: Option<[T; 2]>)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
        vstd::std_specs::btree::btree_set_inv(old(triggers)),
    ensures vstd::std_specs::btree::btree_set_inv(final(triggers)),
        final(triggers)@ == if base || candidate { old(triggers)@.union(rules@.to_set()) } else { old(triggers)@ },
        selected == if final(triggers)@.is_empty() { None } else { Some(endpoints) },
{
    if integration_required(triggers, base, candidate, rules) { Some(endpoints) } else { None }
}

}
