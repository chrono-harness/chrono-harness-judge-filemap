//! Stable registration record identities and set normalization, owned by FILEMAP impact.
#[cfg(verus_keep_ghost)]
use super::graph_key::equal_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_graph::equal_text;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Direct definitions suffice when the plan cannot name any actions.
fn plan_actions<T, A, F: FnOnce() -> Vec<A>>(operations: &[T], scan: F) -> (actions: Vec<A>)
    requires operations.len() > 0 ==> scan.requires(()),
    ensures if operations.len() == 0 { actions@ == Seq::<A>::empty() }
        else { scan.ensures((), actions) },
{
    if operations.is_empty() { Vec::new() } else { scan() }
}

fn array_order<T, F: FnOnce(Vec<T>) -> Vec<T>>(ordered: bool, items: Vec<T>, sort: F)
    -> (out: Vec<T>)
    requires !ordered ==> sort.requires((items,)),
    ensures if ordered { out@ == items@ } else { sort.ensures((items,), out) },
{
    if ordered { items } else { sort(items) }
}

/// Reuse the first equivalent operation, extending the table only on a miss.
fn operation_slot<T: Copy, F: Fn(T) -> bool>(others: &mut Vec<T>, value: T, same: F)
    -> (slot: usize)
    requires forall|i: int| 0 <= i < old(others).len() ==> same.requires((#[trigger] old(others)@[i],)),
    ensures
        slot <= old(others).len(),
        forall|i: int| 0 <= i < slot ==> same.ensures((#[trigger] old(others)@[i],), false),
        if slot < old(others).len() {
            final(others)@ == old(others)@ && same.ensures((old(others)@[slot as int],), true)
        } else { final(others)@ == old(others)@.push(value) },
{
    for i in 0..others.len()
        invariant
            others@ == old(others)@,
            forall|j: int| 0 <= j < others.len() ==> same.requires((#[trigger] others@[j],)),
            forall|j: int| 0 <= j < i ==> same.ensures((#[trigger] others@[j],), false),
    {
        if same(others[i]) { return i; }
    }
    let slot = others.len();
    others.push(value);
    slot
}

pub open spec fn escaped(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() } else {
        escaped(s.drop_last()) + if s.last() == '~' { seq!['~', '0'] }
            else if s.last() == '/' { seq!['~', '1'] } else { seq![s.last()] }
    }
}

pub fn escape(s: &str) -> (out: String)
    ensures out@ == escaped(s@),
{
    let mut out = String::new();
    for c in it: s.chars()
        invariant it.seq() == s@, out@ == escaped(s@.take(it.index())),
    {
        proof {
            assert(s@.take(it.index()+1) =~= s@.take(it.index()).push(c));
            assert(s@.take(it.index()+1).drop_last() =~= s@.take(it.index()));
            reveal_with_fuel(escaped, 2);
        }
        if c == '~' { out.push('~'); out.push('0'); }
        else if c == '/' { out.push('~'); out.push('1'); }
        else { out.push(c); }
    }
    assert(s@.take(s@.len() as int) =~= s@);
    out
}

/// Rules without a target kind affect the registration document itself.
fn record_target<'a>(kind: Option<&'a str>, id: &'a str, document: &'a str)
    -> (out: (&'a str, &'a str))
    ensures out == match kind { Some(k) => (k, id), None => ("file", document) },
{
    match kind { Some(k) => (k, id), None => ("file", document) }
}

/// The optional setting is reported at the containing object when absent.
fn setting_pointer(section: &str, field: &str, present: bool) -> (out: String)
    ensures out@ == if present { "/"@ + section@ + "/"@ + field@ } else { "/"@ + section@ },
{
    use vstd::string::StringExecFns;
    let path = "/".to_owned().concat(section);
    if present { path.concat("/").concat(field) } else { path }
}

fn eligible_owners<T>(project: T, script: T, has_project: bool, has_script: bool)
    -> (out: [Option<T>; 2])
    ensures out[0] == (if has_project { Some(project) } else { None }),
        out[1] == (if has_script { Some(script) } else { None }),
{
    [if has_project { Some(project) } else { None },
        if has_script { Some(script) } else { None }]
}

/// Only a physical FILEMAP file row may carry a fragment locator.
pub fn file_locator<T>(scope: &str, collection: &str, locator: Option<T>) -> (out: Option<T>)
    ensures out == if scope@ == "filemap"@ && collection@ == "files"@ { locator } else { None },
{
    if equal_text(scope, "filemap") && equal_text(collection, "files") { locator } else { None }
}

pub fn converted_schema(observed: Option<u64>, original: u64) -> (converted: bool)
    ensures converted == (observed != Some(original)),
{ match observed { Some(version) => version != original, None => true } }

pub fn has_priority(count: Option<usize>) -> (used: bool)
    ensures used == (count matches Some(n) && n > 0),
{ match count { Some(n) => n > 0, None => false } }

pub fn selected_aliases<T>(enabled: bool, aliases: Option<T>) -> (out: Option<T>)
    ensures out == if enabled { aliases } else { None },
{ if enabled { aliases } else { None } }

pub enum FieldDifference { Equal, Members, Leaf }
/// Only differing pairs of objects are descended. Arrays, type changes and additions remain atomic.
pub fn field_difference(equal: bool, both_objects: bool) -> (kind: FieldDifference)
    ensures kind == if equal { FieldDifference::Equal }
        else if both_objects { FieldDifference::Members } else { FieldDifference::Leaf },
{
    if equal { FieldDifference::Equal }
    else if both_objects { FieldDifference::Members }
    else { FieldDifference::Leaf }
}

#[derive(Clone, Copy)]
pub enum InventoryRule {
    Rows {
        identity: &'static str,
        target_kind: Option<&'static str>,
        test_aliases: bool,
        artifact_owners: bool,
    },
    ExecutionUnits,
    Scheduling,
    Plans,
    ProjectEdges,
    CostModels,
    Owners,
    Environment,
    Field,
}

pub const INVENTORY_RULES: [(&'static str, &'static str, InventoryRule); 15] = [
    ("filemap", "files", InventoryRule::Rows { identity: "path", target_kind: Some("file"), test_aliases: true, artifact_owners: false }),
    ("projects", "projects", InventoryRule::Rows { identity: "id", target_kind: Some("project"), test_aliases: true, artifact_owners: false }),
    ("projects", "scripts", InventoryRule::Rows { identity: "id", target_kind: Some("script"), test_aliases: true, artifact_owners: false }),
    ("judges", "judges", InventoryRule::Rows { identity: "id", target_kind: Some("judge"), test_aliases: true, artifact_owners: false }),
    ("filemap", "test_costs", InventoryRule::Rows { identity: "test", target_kind: Some("test"), test_aliases: false, artifact_owners: false }),
    ("config", "tools", InventoryRule::Rows { identity: "id", target_kind: Some("tool"), test_aliases: true, artifact_owners: false }),
    ("workflow", "stability", InventoryRule::Rows { identity: "id", target_kind: None, test_aliases: false, artifact_owners: false }),
    ("config", "artifacts", InventoryRule::Rows { identity: "path", target_kind: None, test_aliases: false, artifact_owners: true }),
    ("config", "execution_units", InventoryRule::ExecutionUnits),
    ("filemap", "execution_scheduling", InventoryRule::Scheduling),
    ("filemap", "execution_plans", InventoryRule::Plans),
    ("filemap", "project_edges", InventoryRule::ProjectEdges),
    ("filemap", "cost_models", InventoryRule::CostModels),
    ("projects", "owners", InventoryRule::Owners),
    ("config", "environment", InventoryRule::Environment),
];

pub fn inventory_rule(scope: &str, field: &str) -> (rule: InventoryRule)
    ensures
        exists|i: int| 0 <= i < INVENTORY_RULES@.len()
            && (#[trigger] INVENTORY_RULES@[i]).0@ == scope@
            && INVENTORY_RULES@[i].1@ == field@
            && INVENTORY_RULES@[i].2 == rule
            && (forall|before: int| 0 <= before < i
                ==> (#[trigger] INVENTORY_RULES@[before]).0@ != scope@
                    || INVENTORY_RULES@[before].1@ != field@)
        || rule == InventoryRule::Field
            && (forall|i: int| 0 <= i < INVENTORY_RULES@.len()
                ==> (#[trigger] INVENTORY_RULES@[i]).0@ != scope@ || INVENTORY_RULES@[i].1@ != field@),
{
    let rules = INVENTORY_RULES;
    for i in 0..rules.len()
        invariant rules@ == INVENTORY_RULES@,
            forall|j: int| 0 <= j < i
                ==> (#[trigger] rules@[j]).0@ != scope@ || rules@[j].1@ != field@,
    {
        let (registered_scope, registered_field, rule) = rules[i];
        if equal_text(scope, registered_scope) && equal_text(field, registered_field) {
            assert(INVENTORY_RULES@[i as int].2 == rule);
            return rule;
        }
    }
    InventoryRule::Field
}

/// JSON string observations use exact text equality. Absent and non-string fields do not match.
pub fn matches_declaration(observed: Option<&str>, declared: &str) -> (matches: bool)
    ensures matches == (observed matches Some(value) && value@ == declared@),
{
    match observed {
        Some(value) => equal_text(value, declared),
        None => false,
    }
}

/// Every matching row is retained in input order, including repeated targets.
pub fn matching_targets<T: Copy>(rows: &[(T, Option<&str>)], declared: &str)
    -> (targets: Vec<T>)
    ensures targets@ == rows@.filter(|row: (T, Option<&str>)|
        row.1 matches Some(value) && value@ == declared@).map_values(|row: (T, Option<&str>)| row.0),
{
    let mut targets = Vec::new();
    for i in 0..rows.len()
        invariant targets@ == rows@.take(i as int).filter(|row: (T, Option<&str>)|
            row.1 matches Some(value) && value@ == declared@).map_values(|row: (T, Option<&str>)| row.0),
    {
        let row = rows[i];
        if matches_declaration(row.1, declared) {
            targets.push(row.0);
        }
        proof {
            let prefix = rows@.take(i as int);
            let matching = |row: (T, Option<&str>)| row.1 matches Some(value) && value@ == declared@;
            assert(rows@.take(i as int + 1) =~= prefix.push(row));
            prefix.lemma_filter_push(row, matching);
        }
    }
    assert(rows@.take(rows.len() as int) =~= rows@);
    targets
}

pub fn declares_name(names: &[&str], declared: &str) -> (found: bool)
    ensures found == (exists|i: int| 0 <= i < names.len() && (#[trigger] names@[i])@ == declared@),
{
    for i in 0..names.len()
        invariant forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ != declared@,
    {
        if equal_text(names[i], declared) {
            assert(names@[i as int]@ == declared@);
            return true;
        }
    }
    false
}

/// Retain every named unit once in declaration order, even with repeated owners.
fn shared_units<'a, T>(owners: &[&str], units: &'a [(&str, T)]) -> (selected: Vec<&'a T>)
    ensures selected@ == units@.filter(|row: (&str, T)| exists|j: int| 0 <= j < owners.len()
        && (#[trigger] owners@[j])@ == row.0@).map_values(|row: (&str, T)| &row.1),
{
    let mut selected = Vec::new();
    for i in 0..units.len()
        invariant selected@ == units@.take(i as int).filter(|row: (&str, T)| exists|j: int| 0 <= j < owners.len()
            && (#[trigger] owners@[j])@ == row.0@).map_values(|row: (&str, T)| &row.1),
    {
        let row = &units[i];
        if declares_name(owners, row.0) {
            selected.push(&row.1);
        }
        proof {
            let prefix = units@.take(i as int);
            assert(units@.take(i as int + 1) =~= prefix.push(*row));
            prefix.lemma_filter_push(*row, |row: (&str, T)| exists|j: int| 0 <= j < owners.len()
                && (#[trigger] owners@[j])@ == row.0@);
        }
    }
    assert(units@.take(units.len() as int) =~= units@);
    selected
}

/// A claim affects a plan when an operation in that plan is named by the claim's conflict set.
pub fn plan_has_claim(operations: &[&str], affected: &[&str]) -> (found: bool)
    ensures found == (exists|i: int, j: int| 0 <= i < operations.len() && 0 <= j < affected.len()
        && (#[trigger] operations@[i])@ == (#[trigger] affected@[j])@),
{
    for i in 0..operations.len()
        invariant forall|k: int, j: int| 0 <= k < i && 0 <= j < affected.len()
            ==> (#[trigger] operations@[k])@ != (#[trigger] affected@[j])@,
    {
        if declares_name(affected, operations[i]) {
            assert(exists|j: int| 0 <= j < affected.len() && (#[trigger] affected@[j])@ == operations@[i as int]@);
            return true;
        }
    }
    false
}
}
#[cfg(not(verus_keep_ghost))]
use crate::registration::{Endpoint, NodeView};
#[cfg(not(verus_keep_ghost))]
use crate::verified_graph::{PlanAction, PlanOperation, endpoint_role, plan_owner_names};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct Record {
    pub path: String,
    /// JSON Pointer within the original source when registration supplies a row locator.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_pointer: Option<String>,
    pub targets: BTreeSet<String>,
    pub value: Value,
}
#[cfg(not(verus_keep_ghost))]
impl crate::verified_graph::RecordTargets for Record {
    // verus-boundary 8b8a0b84af257e88cc2db90fd4e43a09c4094e69c414937c26b16ca31639d819 Expose borrowed targets from the standard BTreeSet to register_record_change.
    fn target_rows(&self) -> Vec<&String> {
        self.targets.iter().collect()
    }
}

/// Keep the input location only while producing findings.
#[cfg(not(verus_keep_ghost))]
pub(crate) struct InputRecord {
    pub record: Record,
    pub pointer: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct RecordPair {
    pub base: Option<Record>,
    pub candidate: Option<Record>,
}
pub mod target_policy {
    #[cfg(not(verus_keep_ghost))]
    use vstd::prelude::verus;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    verus! {
    pub const BOUND: usize = 64 * 1024 * 1024;

    pub open spec fn byte_cost(b: u8) -> int {
        if b == 34 || b == 92 || b == 8 || b == 9 || b == 10 || b == 12 || b == 13 { 2 }
        else if b < 32 { 6 } else { 1 }
    }

    pub open spec fn json_cost(bytes: Seq<u8>, end: int) -> int
        decreases end,
    {
        if end <= 0 { 3 } else { json_cost(bytes, end - 1) + byte_cost(bytes[end - 1]) }
    }

    /// One byte beyond the wire limit represents every ineligible larger size.
    pub fn add_cost(a: usize, b: usize) -> (out: usize)
        ensures out == if a + b > BOUND { BOUND + 1 } else { a + b },
    {
        if a > BOUND || b > BOUND - a { BOUND + 1 } else { a + b }
    }

    pub fn target_cost(bytes: &[u8]) -> (cost: usize)
        ensures cost == if json_cost(bytes@, bytes.len() as int) > BOUND { BOUND + 1 }
            else { json_cost(bytes@, bytes.len() as int) },
    {
        let mut cost: usize = 3;
        for i in 0..bytes.len()
            invariant cost == if json_cost(bytes@, i as int) > BOUND { BOUND + 1 }
                else { json_cost(bytes@, i as int) },
        {
            let b = bytes[i];
            let n: usize = if matches!(b, 34 | 92 | 10 | 13 | 9 | 8 | 12) { 2 }
                else if b < 32 { 6 } else { 1 };
            assert(n == byte_cost(bytes[i as int]));
            cost = add_cost(cost, n);
        }
        cost
    }

    pub fn try_index(scoped: bool, bytes: usize) -> (yes: bool)
        ensures yes == (scoped && 1048576 <= bytes <= BOUND),
    { scoped && bytes >= 1024 * 1024 && bytes <= BOUND }

    pub fn use_index(raw: usize, packed: usize, inline: usize) -> (yes: bool)
        ensures yes == (raw <= BOUND && 2 * packed + 256 < inline),
    { raw <= BOUND && inline > 256 && packed <= (inline - 257) / 2 }

    pub fn ordered_slots(ids: &[usize]) -> (yes: bool)
        ensures yes == (ids.len() > 0 && forall|i:int| 1 <= i < ids.len()
            ==> ids@[i-1] < #[trigger] ids@[i]),
    {
        if ids.len() == 0 { return false; }
        for i in 1..ids.len()
            invariant ids.len() > 0, forall|j:int| 1 <= j < i
                ==> ids@[j-1] < #[trigger] ids@[j],
        {
            if ids[i-1] >= ids[i] {
                assert(ids@[i as int - 1] >= ids@[i as int]);
                return false;
            }
        }
        true
    }

    pub fn charge(remaining: usize, cost: usize, slot: usize, count: usize)
        -> (out: Result<usize, &'static str>)
        ensures match out {
            Ok(left) => cost <= remaining && slot < count && left + cost == remaining,
            Err(e) => (cost > remaining && e@ == "expanded targets exceed bound"@)
                || (cost <= remaining && slot >= count && e@ == "missing target slot"@),
        },
    {
        if cost > remaining { Err("expanded targets exceed bound") }
        else if slot >= count { Err("missing target slot") }
        else { Ok(remaining - cost) }
    }

    pub fn complete_index(size: usize, trailing: usize) -> (valid: bool)
        ensures valid == (size <= BOUND && trailing == 0),
    { size <= BOUND && trailing == 0 }

    pub fn canonical_index(count: usize, same_encoding: bool) -> (valid: bool)
        ensures valid == (count > 0 && same_encoding),
    { count != 0 && same_encoding }

    pub fn full_index(scoped: bool, nodes: usize) -> (yes: bool)
        ensures yes == (!scoped && nodes >= 4096),
    { !scoped && nodes >= 4096 }

    pub fn file_candidate(same: bool, single: bool, matching: bool, originals: bool) -> (yes: bool)
        ensures yes == (same && single && matching && originals),
    { same && single && matching && originals }

    pub fn insert_inventory(plain: bool, collision: bool, clean: bool) -> (yes: bool)
        ensures yes == (plain && !collision && clean),
    { plain && !collision && clean }

    #[derive(Clone, Copy)]
    pub(crate) enum Format { Full, Targets, Closure }

    pub(crate) enum Wire { Full, Plain, Index(usize) }

    /// Full inventories do not pay for a second traversal of their targets.
    pub(crate) fn wire_format<F: FnOnce() -> usize>(scoped: bool, nodes: usize, measure: F) -> (out: Wire)
        requires scoped || nodes < 4096 ==> measure.requires(()),
        ensures if !scoped && nodes >= 4096 { out is Full }
            else { exists|n: usize| #[trigger] measure.ensures((), n)
                && out == (if scoped && 1048576 <= n <= BOUND { Wire::Index(n) } else { Wire::Plain }) },
    {
        if full_index(scoped, nodes) { return Wire::Full; }
        let n = measure();
        if try_index(scoped, n) { Wire::Index(n) } else { Wire::Plain }
    }

    pub(crate) fn read_rows<V, T, E, I: FnOnce(V) -> Result<T, E>, P: FnOnce(V) -> Result<T, E>>(
        value: V, indexed: bool, expand: I, plain: P,
    ) -> (out: Result<T, E>)
        requires indexed ==> expand.requires((value,)), !indexed ==> plain.requires((value,)),
        ensures if indexed { expand.ensures((value,), out) } else { plain.ensures((value,), out) },
    {
        if indexed { expand(value) } else { plain(value) }
    }

    pub(crate) fn encode_full<F: FnOnce() -> Result<Vec<u8>, String>>(
        raw: usize, compress: F,
    ) -> (out: Result<Vec<u8>, String>)
        requires raw <= BOUND ==> compress.requires(()),
        ensures if raw > BOUND {
            out matches Err(e) && e@ == "full inventory exceeds decoded bound"@
        } else {
            match out {
                Ok(bytes) => compress.ensures((), Ok(bytes)) && 2 * bytes.len() <= BOUND,
                Err(e) => compress.ensures((), Err(e)) || (e@ == "oversized full inventory"@
                    && exists|bytes: Vec<u8>| #[trigger] compress.ensures((), Ok(bytes)) && 2 * bytes.len() > BOUND),
            }
        },
    {
        if !complete_index(raw, 0) { return Err("full inventory exceeds decoded bound".to_owned()); }
        let packed = compress()?;
        if !complete_index(add_cost(packed.len(), packed.len()), 0) {
            return Err("oversized full inventory".to_owned());
        }
        Ok(packed)
    }

    /// The encoded bound precedes inflation. Reject trailing members before JSON parsing.
    pub(crate) fn read_payload<F: FnOnce() -> Result<(Vec<u8>, usize), String>>(
        kind: Format, size: usize, inflate: F,
    ) -> (out: Result<Vec<u8>, String>)
        requires size <= BOUND ==> inflate.requires(()),
        ensures if size > BOUND {
            out matches Err(e) && e@ == (if kind is Full { "oversized full inventory"@ }
                else if kind is Closure { "oversized closure"@ } else { "oversized target index"@ })
        } else {
            match out {
                Ok(raw) => raw.len() <= BOUND && inflate.ensures((), Ok((raw, 0usize))),
                Err(e) => inflate.ensures((), Err(e)) ||
                    (exists|raw: Vec<u8>, tail: usize| #[trigger] inflate.ensures((), Ok((raw, tail)))
                        && (raw.len() > BOUND || tail > 0)
                        && e@ == (if kind is Full { "oversized full inventory or trailing gzip data"@ }
                            else if kind is Closure { "oversized closure or trailing gzip data"@ } else { "oversized target index or trailing gzip data"@ })),
            }
        },
    {
        if !complete_index(size, 0) {
            return Err(match kind {
                Format::Full => "oversized full inventory".to_owned(),
                Format::Targets => "oversized target index".to_owned(),
                Format::Closure => "oversized closure".to_owned(),
            });
        }
        let (raw, tail) = inflate()?;
        if !complete_index(raw.len(), tail) {
            return Err(match kind {
                Format::Full => "oversized full inventory or trailing gzip data".to_owned(),
                Format::Targets => "oversized target index or trailing gzip data".to_owned(),
                Format::Closure => "oversized closure or trailing gzip data".to_owned(),
            });
        }
        Ok(raw)
    }

    /// Restore only a canonical payload, then bind the reconstructed maps.
    pub(crate) fn restore_checked<T, F: FnOnce() -> Result<T, String>, H: FnOnce(&T) -> Result<String, String>>(
        kind: Format, count: usize, canonical: bool, expected: &str, restore: F, hash: H,
    ) -> (out: Result<T, String>)
        requires
            count > 0 && canonical ==> restore.requires(()),
            forall|v: T| count > 0 && canonical && #[trigger] restore.ensures((), Ok(v)) ==> hash.requires((&v,)),
        ensures if count == 0 || !canonical {
            out matches Err(e) && e@ == (if kind is Full { "noncanonical full inventory"@ }
                else if kind is Closure { "noncanonical closure"@ } else { "noncanonical target index"@ })
        } else {
            match out {
                Ok(v) => restore.ensures((), Ok(v)) &&
                    exists|s: String| #[trigger] hash.ensures((&v,), Ok(s)) && s@ == expected@,
                Err(e) => restore.ensures((), Err(e)) ||
                    (exists|v: T| #[trigger] restore.ensures((), Ok(v)) &&
                        (hash.ensures((&v,), Err(e)) ||
                            (exists|s: String| #[trigger] hash.ensures((&v,), Ok(s)) && s@ != expected@
                                && e@ == (if kind is Full { "full inventory digest mismatch"@ }
                                    else if kind is Closure { "closure digest mismatch"@ } else { "indexed record digest mismatch"@ })))),
            }
        },
    {
        if !canonical_index(count, canonical) {
            return Err(match kind {
                Format::Full => "noncanonical full inventory".to_owned(),
                Format::Targets => "noncanonical target index".to_owned(),
                Format::Closure => "noncanonical closure".to_owned(),
            });
        }
        let value = restore()?;
        let digest = hash(&value)?;
        if !super::equal_text(digest.as_str(), expected) {
            return Err(match kind {
                Format::Full => "full inventory digest mismatch".to_owned(),
                Format::Targets => "indexed record digest mismatch".to_owned(),
                Format::Closure => "closure digest mismatch".to_owned(),
            });
        }
        Ok(value)
    }

    pub(crate) fn check_slots(kind: Format, ids: &[usize]) -> (out: Result<(), &'static str>)
        ensures out == if (ids.len() > 0 || kind is Full)
            && (forall|i:int| 1 <= i < ids.len() ==> ids@[i-1] < #[trigger] ids@[i]) {
                Ok(())
            } else if kind is Full { Err("invalid inventory slots") }
            else { Err("invalid target slots") },
    {
        if ids.is_empty() && matches!(kind, Format::Full) { return Ok(()); }
        if ordered_slots(ids) { return Ok(()); }
        match kind {
            Format::Full => Err("invalid inventory slots"),
            Format::Targets | Format::Closure => Err("invalid target slots"),
        }
    }

    /// A bad slot or exhausted budget prevents the clone and insertion.
    pub(crate) fn insert_slot<F: FnOnce(usize) -> bool>(
        kind: Format, left: usize, cost: usize, slot: usize, count: usize, insert: F,
    ) -> (out: Result<usize, &'static str>)
        requires cost <= left && slot < count ==> insert.requires((slot,)),
        ensures if cost > left { out matches Err(e) && e@ == "expanded targets exceed bound"@ }
            else if slot >= count { out matches Err(e) && e@ == "missing target slot"@ }
            else { exists|fresh: bool| #[trigger] insert.ensures((slot,), fresh) &&
                if kind is Full && !fresh { out == Err("duplicate inventory target") }
                else { out matches Ok(n) && n + cost == left } },
    {
        let remaining = charge(left, cost, slot, count)?;
        let fresh = insert(slot);
        if !fresh && matches!(kind, Format::Full) { return Err("duplicate inventory target"); }
        Ok(remaining)
    }

    /// The packed witness replaces the entire inline closure in a scoped impact.
    pub fn closure_payload<T>(packed: Option<T>, scoped: bool, inline: bool, full: bool)
        -> (out: Result<Option<T>, &'static str>)
        ensures out == if packed is Some && (!scoped || inline || full) {
            Err("mixed or unscoped closure")
        } else { Ok(packed) },
    {
        if packed.is_some() && (!scoped || inline || full) { Err("mixed or unscoped closure") }
        else { Ok(packed) }
    }

    /// Charge the hex expansion and header before choosing the compressed wire.
    pub(crate) fn encode_closure<F: FnOnce() -> Result<Vec<u8>, String>>(
        raw: usize, compress: F,
    ) -> (out: Result<Option<Vec<u8>>, String>)
        requires 1048576 <= raw <= BOUND ==> compress.requires(()),
        ensures if 1048576 <= raw <= BOUND {
            match out {
                Ok(Some(bytes)) => compress.ensures((), Ok(bytes)) && 2 * bytes.len() + 256 < raw,
                Ok(None) => exists|bytes: Vec<u8>| #[trigger] compress.ensures((), Ok(bytes))
                    && 2 * bytes.len() + 256 >= raw,
                Err(e) => compress.ensures((), Err(e)),
            }
        } else { out == Ok(None) },
    {
        if !try_index(true, raw) { return Ok(None); }
        let bytes = compress()?;
        if use_index(raw, bytes.len(), raw) { Ok(Some(bytes)) } else { Ok(None) }
    }

    pub(crate) fn inventory_payload<T>(packed: Option<T>, hash: bool, rows: bool, nodes: bool)
        -> (out: Result<Option<T>, &'static str>)
        ensures out == if packed is Some && (hash || rows || nodes) {
            Err("mixed full and inline inventory")
        } else { Ok(packed) },
    {
        if packed.is_some() && (hash || rows || nodes) { Err("mixed full and inline inventory") }
        else { Ok(packed) }
    }
    }
}

#[cfg(not(verus_keep_ghost))]
pub use target_index::{decode_impact, decode_records, wire_impact};

#[cfg(not(verus_keep_ghost))]
mod target_index {
    use super::*;
    use crate::Impact;
    use flate2::{Compression, bufread::GzDecoder, write::GzEncoder};
    use sha2::{Digest, Sha256};
    use std::io::Read;

    type Rows = BTreeMap<String, RecordPair>;
    type Nodes = BTreeMap<String, crate::NodePair>;
    use super::target_policy::*;

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Indexed {
        rows: Rows,
        target_index_v1: String,
        records_sha256: String,
    }

    // verus-boundary 8739579963e74c4aea17a3bc307f62305e4161150ca08a6f4e484f8e98b3e5fe Serialize ordered records through Serde into the SHA-256 writer.
    fn digest(rows: &Rows) -> Result<String, String> {
        let mut hash = digest_io::IoWrapper(Sha256::new());
        serde_json::to_writer(&mut hash, rows).map_err(|e| e.to_string())?;
        Ok(hex::encode(hash.0.finalize()))
    }

    // Slots follow record ID order, base then candidate, skipping absent endpoints.
    // verus-boundary f8cb722aae026e0aff4947edf9c9a1a04634a3c39b0ba5efa181d46812aea6c5 Borrow target sets in BTreeMap order through the standard base and candidate iterators.
    fn slots(rows: &mut Rows) -> impl Iterator<Item = &mut BTreeSet<String>> {
        rows.values_mut()
            .flat_map(|pair| pair.base.iter_mut().chain(&mut pair.candidate))
            .map(|record| &mut record.targets)
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Inventory {
        rows: Rows,
        nodes: Nodes,
        files: BTreeMap<String, (Record, Vec<usize>)>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct PackedBody {
        gzip_hex: String,
        sha256: String,
    }

    // verus-boundary b467695545fd4dc7fb0a6a1f85187844332f686acee4c1500e02d19e248918ec Hash the complete ordered Serde maps before factoring or after reconstruction.
    fn inventory_hash(rows: &Rows, nodes: &Nodes) -> Result<String, String> {
        let mut hash = digest_io::IoWrapper(Sha256::new());
        serde_json::to_writer(&mut hash, &(rows, nodes)).map_err(|e| e.to_string())?;
        Ok(hex::encode(hash.0.finalize()))
    }

    // verus-boundary 57fd55fc73badf83c4d286279f06e27026c2f9bdbc28ada1beb08a3cd5045ae4 Factor file_candidate rows from BTreeMap and use encode_full to bound the Serde and gzip representations.
    fn pack_inventory(mut impact: Impact) -> Result<Value, String> {
        let mut rows = std::mem::take(&mut impact.records);
        let mut nodes = std::mem::take(&mut impact.nodes);
        let sha256 = inventory_hash(&rows, &nodes)?;
        let mut files = BTreeMap::new();
        nodes.retain(|node, pair| {
            let Some(path) = node.strip_prefix("file:") else {
                return true;
            };
            let id = format!("/records/filemap/files/{}", escape(path));
            let Some(row) = rows.get(&id) else {
                return true;
            };
            let Some(record) = &row.base else { return true };
            let same_definition = |defs: &[crate::NodeDefinition]| {
                matches!(defs, [d]
                if d.identity == *node && d.value == record.value)
            };
            if !file_candidate(
                row.base == row.candidate,
                record.targets.len() == 1 && record.targets.contains(node),
                record.value["path"].as_str() == Some(path),
                same_definition(&pair.base_definitions)
                    && same_definition(&pair.candidate_definitions),
            ) {
                return true;
            }
            let mut template = record.clone();
            template.targets.clear();
            template.value.as_object_mut().unwrap().remove("path");
            files.insert(path.to_owned(), (template, Vec::new()));
            rows.remove(&id);
            false
        });
        let mut references = 0;
        for (id, set) in slots(&mut rows).enumerate() {
            set.retain(|target| {
                if let Some((_, ids)) = target.strip_prefix("file:").and_then(|p| files.get_mut(p))
                {
                    references = add_cost(references, target_cost(target.as_bytes()));
                    ids.push(id);
                    false
                } else {
                    true
                }
            });
        }
        if !complete_index(references, 0) {
            return Err("expanded targets exceed bound".into());
        }
        let data = Inventory { rows, nodes, files };
        let raw = serde_json::to_vec(&data).map_err(|e| e.to_string())?;
        let packed = encode_full(raw.len(), || {
            let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
            std::io::Write::write_all(&mut encoder, &raw).map_err(|e| e.to_string())?;
            encoder.finish().map_err(|e| e.to_string())
        })?;
        let mut value = serde_json::to_value(impact).map_err(|e| e.to_string())?;
        let fields = value.as_object_mut().unwrap();
        fields.remove("records");
        fields.remove("nodes");
        value["full_inventory_v1"] = json!(PackedBody {
            gzip_hex: hex::encode(packed),
            sha256
        });
        Ok(value)
    }

    // verus-boundary f40a60642c03f209eb3ccd78af4b3771d0dcc4b63e6f986259f4e1d279b976d2 Use check_slots and insert_slot to restore ordered file references and insert_inventory before map reconstruction.
    fn restore_inventory(mut data: Inventory) -> Result<(Rows, Nodes), String> {
        let mut targets: Vec<_> = slots(&mut data.rows).collect();
        let mut left = BOUND;
        for (path, (_, ids)) in &data.files {
            check_slots(Format::Full, ids)?;
            let name = format!("file:{path}");
            let cost = target_cost(name.as_bytes());
            for &slot in ids {
                left = insert_slot(Format::Full, left, cost, slot, targets.len(), |i| {
                    targets[i].insert(name.clone())
                })?;
            }
        }
        drop(targets);
        for (path, (mut row, _)) in data.files {
            let id = format!("/records/filemap/files/{}", escape(&path));
            let name = format!("file:{path}");
            if !insert_inventory(
                row.targets.is_empty(),
                data.rows.contains_key(&id) || data.nodes.contains_key(&name),
                row.value.is_object() && row.value.get("path").is_none(),
            ) {
                return Err("conflicting file inventory".into());
            }
            row.value["path"] = Value::String(path);
            row.targets.insert(name.clone());
            let definition = crate::NodeDefinition {
                identity: name.clone(),
                value: row.value.clone(),
            };
            data.nodes.insert(
                name,
                crate::NodePair {
                    base_definitions: vec![definition.clone()],
                    candidate_definitions: vec![definition],
                },
            );
            data.rows.insert(
                id,
                RecordPair {
                    base: Some(row.clone()),
                    candidate: Some(row),
                },
            );
        }
        Ok((data.rows, data.nodes))
    }

    // verus-boundary 770780d4800d9596a8b77c809898fa5edb69cf21ef6ea75e9fe9939b3e4c28e8 Adapt full inventory Serde, gzip and hash operations to read_payload and restore_checked.
    fn unpack(packed: PackedBody) -> Result<(Rows, Nodes), String> {
        let raw = read_payload(Format::Full, packed.gzip_hex.len(), || {
            inflate(packed.gzip_hex)
        })?;
        let data: Inventory = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
        restore_checked(
            Format::Full,
            raw.len(),
            serde_json::to_vec(&data).map_err(|e| e.to_string())? == raw,
            &packed.sha256,
            || restore_inventory(data),
            |(rows, nodes)| inventory_hash(rows, nodes),
        )
    }

    // verus-boundary c5e3404c70fdb73fc7fd91d885b4ec776ee781a1654c3e935b608e6d2738d0c2 Bind typed Serde, gzip and SHA-256 to closure_payload, inventory_payload, read_payload and restore_checked.
    pub fn decode_impact(mut value: Value) -> Result<Impact, serde_json::Error> {
        use serde::de::Error;
        let closure = value.as_object_mut().and_then(|v| v.remove("closure_v1"));
        if let Some(payload) = closure_payload(
            closure,
            value.get("inventory_sha256").is_some_and(Value::is_string),
            value.get("closure").is_some(),
            value.get("full_inventory_v1").is_some(),
        )
        .map_err(serde_json::Error::custom)?
        {
            let packed: PackedBody = serde_json::from_value(payload)?;
            let raw = read_payload(Format::Closure, packed.gzip_hex.len(), || {
                inflate(packed.gzip_hex)
            })
            .map_err(serde_json::Error::custom)?;
            let decoded: crate::verified_graph::Closure = serde_json::from_slice(&raw)?;
            let canonical = serde_json::to_value(decoded)?;
            value["closure"] = restore_checked(
                Format::Closure,
                raw.len(),
                serde_json::to_vec(&canonical)? == raw,
                &packed.sha256,
                || Ok(canonical),
                |_| Ok(hex::encode(Sha256::digest(&raw))),
            )
            .map_err(serde_json::Error::custom)?;
        }
        let packed = value
            .as_object_mut()
            .and_then(|v| v.remove("full_inventory_v1"));
        let Some(packed) = inventory_payload(
            packed,
            value.get("inventory_sha256").is_some(),
            value.get("records").is_some(),
            value.get("nodes").is_some(),
        )
        .map_err(serde_json::Error::custom)?
        else {
            return serde_json::from_value(value);
        };
        value["records"] = json!({});
        value["nodes"] = json!({});
        let mut impact: Impact = serde_json::from_value(value)?;
        (impact.records, impact.nodes) =
            unpack(serde_json::from_value(packed)?).map_err(serde_json::Error::custom)?;
        Ok(impact)
    }

    /// Only judge output shares repeated causes. Endpoint witnesses stay inline.
    // verus-boundary 817dc4c18c6fe9534dcb2308363074f68c917d9fc564a710b628015ce38b0e3d Pass scoped Serde output through project_impact and encode_closure, then bind the complete canonical closure with SHA-256.
    pub fn wire_impact(impact: Impact) -> Result<Value, String> {
        let scoped = impact.inventory_sha256.is_some();
        crate::project_impact(scoped, wire_inventory(impact)?, |mut value| {
            let raw = serde_json::to_vec(&value["closure"]).map_err(|e| e.to_string())?;
            let packed = encode_closure(raw.len(), || {
                let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
                std::io::Write::write_all(&mut encoder, &raw).map_err(|e| e.to_string())?;
                encoder.finish().map_err(|e| e.to_string())
            })?;
            if let Some(bytes) = packed {
                value.as_object_mut().unwrap().remove("closure");
                value["closure_v1"] = json!(PackedBody {
                    gzip_hex: hex::encode(bytes),
                    sha256: hex::encode(Sha256::digest(&raw)),
                });
            }
            Ok(value)
        })
    }

    /// Keep small results in their public form. Only the judge wire
    /// shares repeated targets. Ordinary Impact serialization expands all rows.
    // verus-boundary 4f9d0da455b37e144b0c47ef7840243903ad5651e7142f444c336be4b2b39cc5 Adapt wire_format and use_index decisions to ordered target sets, gzip and Serde.
    fn wire_inventory(mut impact: Impact) -> Result<Value, String> {
        let bytes = match wire_format(
            impact.inventory_sha256.is_some(),
            impact.nodes.len(),
            || {
                slots(&mut impact.records)
                    .flat_map(|set| set.iter())
                    .map(|target| target_cost(target.as_bytes()))
                    .fold(0, add_cost)
            },
        ) {
            Wire::Full => return pack_inventory(impact),
            Wire::Plain => return serde_json::to_value(impact).map_err(|e| e.to_string()),
            Wire::Index(bytes) => bytes,
        };
        let mut rows = std::mem::take(&mut impact.records);
        let records_sha256 = digest(&rows)?;
        let mut index: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for (slot, targets) in slots(&mut rows).enumerate() {
            for target in std::mem::take(targets) {
                index.entry(target).or_default().push(slot);
            }
        }
        let raw = serde_json::to_vec(&index).map_err(|e| e.to_string())?;
        let mut encoder = GzEncoder::new(Vec::new(), Compression::best());
        std::io::Write::write_all(&mut encoder, &raw).map_err(|e| e.to_string())?;
        let packed = encoder.finish().map_err(|e| e.to_string())?;
        let mut out = serde_json::to_value(impact).map_err(|e| e.to_string())?;
        out["records"] = if !use_index(raw.len(), packed.len(), bytes) {
            restore(rows, index)
                .and_then(|rows| serde_json::to_value(rows).map_err(|e| e.to_string()))?
        } else {
            json!(Indexed {
                rows,
                target_index_v1: hex::encode(packed),
                records_sha256
            })
        };
        Ok(out)
    }

    // verus-boundary ba293c8a981522f709e908a0e0e0f33aefdfbf444911e3afa794ba150e19db6d Observe inline target sets and apply check_slots and insert_slot to each decoded index list.
    fn restore(mut rows: Rows, index: BTreeMap<String, Vec<usize>>) -> Result<Rows, String> {
        let mut sets: Vec<_> = slots(&mut rows).collect();
        if sets.iter().any(|s| !s.is_empty()) {
            return Err("mixed inline and indexed targets".into());
        }
        let mut remaining = BOUND;
        for (target, ids) in index {
            check_slots(Format::Targets, &ids)?;
            let cost = target_cost(target.as_bytes());
            for id in ids {
                remaining = insert_slot(Format::Targets, remaining, cost, id, sets.len(), |i| {
                    sets[i].insert(target.clone())
                })?;
            }
        }
        Ok(rows)
    }

    // verus-boundary ee01a1f73483a688f54771765c76ed8812bedbebdafa51643a6304d9bb214983 Decode hex and read at most BOUND + 1 bytes from the gzip member, preserving the native trailing byte count.
    fn inflate(encoded: String) -> Result<(Vec<u8>, usize), String> {
        let bytes = hex::decode(encoded).map_err(|e| e.to_string())?;
        let mut decoder = GzDecoder::new(bytes.as_slice());
        let mut raw = Vec::new();
        decoder
            .by_ref()
            .take(BOUND as u64 + 1)
            .read_to_end(&mut raw)
            .map_err(|e| e.to_string())?;
        Ok((raw, decoder.into_inner().len()))
    }

    // verus-boundary cd53789d714a30c9c5729dfd520a50395850bbbb05bdd90a9f858d5df07121af Adapt indexed record JSON, gzip and hash operations to read_payload and restore_checked.
    fn expand(packed: Indexed) -> Result<Rows, String> {
        let raw = read_payload(Format::Targets, packed.target_index_v1.len(), || {
            inflate(packed.target_index_v1)
        })?;
        let index: BTreeMap<String, Vec<usize>> =
            serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
        restore_checked(
            Format::Targets,
            index.len(),
            serde_json::to_vec(&index).map_err(|e| e.to_string())? == raw,
            &packed.records_sha256,
            || restore(packed.rows, index),
            digest,
        )
    }

    // verus-boundary cf2fea9081d0aebb02a51aa29c7bead7ae530f8d325aa0ba3121cc6fed249d75 Use read_rows to dispatch the observed JSON type of target_index_v1.
    pub fn decode_records<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Rows, D::Error> {
        use serde::de::Error;
        let value = Value::deserialize(d)?;
        let indexed = value["target_index_v1"].is_string();
        read_rows(
            value,
            indexed,
            |value| {
                expand(serde_json::from_value(value).map_err(D::Error::custom)?)
                    .map_err(D::Error::custom)
            },
            |value| serde_json::from_value(value).map_err(D::Error::custom),
        )
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct Change {
    pub record: String,
    pub fields: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7d0b2ddaedaac8a53b701f10c34e51e4cd805e6eabd2dfc0362f2de7e44223a0 Borrow strings or supply Serde value equality to operation_slot.
fn observed_operation<'a>(value: &'a Value, others: &mut Vec<&'a Value>) -> PlanOperation<'a> {
    if let Some(name) = value.as_str() {
        return PlanOperation::Name(name);
    }
    PlanOperation::Other(operation_slot(others, value, |item| item == value))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b0b13b475a9d10072f073c362d7727438cc3429b2a1ba31443badea2b7eacab2 Decode plan actions through plan_actions and collect plan_owner_names into the target BTreeSet.
fn plan_targets(
    test: &str,
    plan: Option<&Value>,
    nodes: &BTreeMap<String, NodeView>,
) -> BTreeSet<String> {
    let definitions = nodes
        .get(test)
        .into_iter()
        .flat_map(|node| &node.definitions)
        .map(|definition| definition.identity.as_str())
        .collect();
    let mut others = Vec::new();
    let operations: Vec<_> = plan
        .and_then(|plan| plan["operations"].as_array())
        .into_iter()
        .flatten()
        .map(|value| observed_operation(value, &mut others))
        .collect();
    let actions = plan_actions(&operations, || {
        let mut actions = Vec::new();
        for (owner, node) in nodes {
            for definition in &node.definitions {
                if let Some(methods) = definition.value["actions"].as_object() {
                    for method in methods.values() {
                        actions.push(PlanAction {
                            owner,
                            role: endpoint_role(node.kind),
                            operation: observed_operation(&method["operation"], &mut others),
                        });
                    }
                }
            }
        }
        actions
    });
    plan_owner_names(definitions, &actions, &operations)
        .into_iter()
        .map(str::to_owned)
        .collect()
}
/// Argument vectors, plan sequences and launch priorities preserve semantic order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 992deab6820459627452c69af1ed88e20ec8ef2605a972fbfb1dcba058a5aa76 Recode Serde objects and arrays, passing ordered_array_field and JSON sorting to array_order.
fn normalize(v: &Value, key: &str) -> Value {
    match v {
        Value::Array(a) => {
            let items = a.iter().map(|v| normalize(v, "")).collect();
            Value::Array(array_order(
                crate::verified_graph::ordered_array_field(key),
                items,
                |mut rows| {
                    rows.sort_by_cached_key(|v| serde_json::to_string(v).unwrap());
                    rows
                },
            ))
        }
        Value::Object(o) => Value::Object(
            o.iter()
                .map(|(k, v)| (k.clone(), normalize(v, k)))
                .collect(),
        ),
        _ => v.clone(),
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary aba3841a91d6997df13ace9b218ceceac4143f549b4b11025f9f812c34638afa Project identity fields out of JSON declaration rows.
fn declaration_rows<'a>(rows: &'a Value, field: &str) -> Vec<(&'a Value, Option<&'a str>)> {
    rows.as_array()
        .unwrap()
        .iter()
        .map(|row| (row, row[field].as_str()))
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ad7ced0d2086659e6f8209e41d1d2ee14be228c70d7d8607b82ce791a6529319 Borrow the string entries of a JSON array.
fn declared_names(value: &Value) -> Vec<&str> {
    value
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b2991eeafac885c2cc46379f7005f7199a5bfdd9230b33bf3718459dbccc43b0 Adapt five JSON documents to inventory_rule and the verified record, plan and claim selectors. Union the target sets selected by shared_units.
pub fn inventory(
    r: &Endpoint,
    nodes: &BTreeMap<String, NodeView>,
    effective_environment: Option<&BTreeMap<String, String>>,
) -> BTreeMap<String, InputRecord> {
    let mut out = BTreeMap::new();
    for (scope, value, path) in [
        // The policy record points at the effective target's real path.  The
        // request/registration entry path remains available through the
        // Registrations identity and is never substituted for this source.
        ("config", r.config(), r.effective_config_path()),
        (
            "projects",
            r.projects(),
            r.config()["registries"]["projects"].as_str().unwrap(),
        ),
        (
            "filemap",
            r.filemap(),
            r.config()["registries"]["filemap"].as_str().unwrap(),
        ),
        (
            "judges",
            r.judges(),
            r.config()["registries"]["judges"].as_str().unwrap(),
        ),
        (
            "workflow",
            r.workflow(),
            r.config()["registries"]["workflow"].as_str().unwrap(),
        ),
    ] {
        let converted = converted_schema(
            value["schema_version"].as_u64(),
            r.original_schemas()[scope].1,
        );
        let mut add = |collection: &str, key: &str, pointer: String, entry: &Value, targets| {
            let origin = file_locator(scope, collection, r.file_origins.get(key));
            let (source, local_pointer) = origin.map_or((path, pointer.as_str()), |origin| {
                (origin.path.as_str(), origin.pointer.as_str())
            });
            let root_pointer = crate::verified_graph::finding_origin::root_pointer(
                path,
                source,
                converted,
                local_pointer,
            );
            out.insert(
                format!("/records/{scope}/{collection}/{}", escape(key)),
                InputRecord {
                    pointer: format!("/{scope}{root_pointer}"),
                    record: Record {
                        path: source.into(),
                        source_pointer: origin.map(|origin| origin.pointer.clone()),
                        targets,
                        value: normalize(entry, collection),
                    },
                },
            );
        };
        for (key, v) in value.as_object().unwrap() {
            match inventory_rule(scope, key) {
                InventoryRule::Rows {
                    identity,
                    target_kind,
                    test_aliases,
                    artifact_owners,
                } => {
                    let outputs: Vec<_> = r
                        .filemap()
                        .get("execution_scheduling")
                        .filter(|_| artifact_owners)
                        .into_iter()
                        .flat_map(|policy| policy["claims"].as_object().unwrap())
                        .flat_map(|(op, claim)| {
                            declared_names(&claim["outputs"])
                                .into_iter()
                                .map(move |path| (op.as_str(), Some(path)))
                        })
                        .collect();
                    for (index, row) in v.as_array().unwrap().iter().enumerate() {
                        let id = row[identity].as_str().unwrap();
                        let (kind, name) = record_target(target_kind, id, path);
                        let target = format!("{kind}:{name}");
                        let mut targets = BTreeSet::from([target.clone()]);
                        // Artifact ownership is an explicit declaration. Changing/removing
                        // it affects that owner at each endpoint, without deriving any
                        // source directory, language or dependency from the output path.
                        if artifact_owners {
                            let owner = row["owner"].as_str().unwrap();
                            let project = format!("project:{owner}");
                            let script = format!("script:{owner}");
                            let has_project = nodes.contains_key(&project);
                            let has_script = nodes.contains_key(&script);
                            let owners = eligible_owners(project, script, has_project, has_script);
                            targets.extend(owners.into_iter().flatten());
                            let affected = matching_targets(&outputs, id);
                            if !affected.is_empty() {
                                for (test, plan) in
                                    r.filemap()["execution_plans"].as_object().unwrap()
                                {
                                    if plan_has_claim(
                                        &declared_names(&plan["operations"]),
                                        &affected,
                                    ) {
                                        targets.extend(plan_targets(test, Some(plan), nodes));
                                    }
                                }
                            }
                        }
                        if let Some(tests) =
                            selected_aliases(test_aliases, r.active_test_aliases.get(&target))
                        {
                            targets.extend(tests.iter().cloned());
                        }
                        add(key, id, format!("/{key}/{index}"), row, targets);
                    }
                }
                InventoryRule::ExecutionUnits => {
                    // Ownership and shared-operation changes seed only explicitly
                    // named plans at both endpoints.  A test alias alone is not an
                    // execution edge, so retain its registered producer identities.
                    let mut units = Vec::new();
                    for (unit, definition) in v["units"].as_object().into_iter().flatten() {
                        let unit_pointer = format!("/execution_units/units/{}", escape(unit));
                        let members = format!("unit_tests/{}", escape(unit));
                        let mut settings = definition.clone();
                        let tests = settings.as_object_mut().unwrap().remove("tests").unwrap();
                        let mut targets = BTreeSet::new();
                        for (index, member) in tests.as_array().unwrap().iter().enumerate() {
                            let test = member.as_str().unwrap();
                            let owners =
                                plan_targets(test, r.filemap()["execution_plans"].get(test), nodes);
                            targets.extend(owners.iter().cloned());
                            add(
                                &members,
                                test,
                                format!("{unit_pointer}/tests/{index}"),
                                member,
                                owners,
                            );
                        }
                        units.push((unit.as_str(), (unit_pointer, settings, targets)));
                    }
                    for (operation, owners) in
                        v["shared_operations"].as_object().into_iter().flatten()
                    {
                        let names: Vec<_> = owners
                            .as_array()
                            .into_iter()
                            .flatten()
                            .filter_map(Value::as_str)
                            .collect();
                        let targets = shared_units(&names, &units)
                            .into_iter()
                            .flat_map(|(_, _, targets)| targets.iter().cloned())
                            .collect();
                        add(
                            "shared_operations",
                            operation,
                            format!("/execution_units/shared_operations/{}", escape(operation)),
                            owners,
                            targets,
                        );
                    }
                    for (unit, (pointer, settings, targets)) in units {
                        add("units", unit, pointer, &settings, targets);
                    }
                    for field in ["collection_limits", "report_path"] {
                        add(
                            "execution_units",
                            field,
                            setting_pointer(key, field, v.get(field).is_some()),
                            &v[field],
                            BTreeSet::from([format!("file:{path}")]),
                        );
                    }
                }
                InventoryRule::Scheduling => {
                    let all_targets = || {
                        r.filemap()["execution_plans"]
                            .as_object()
                            .unwrap()
                            .iter()
                            .flat_map(|(test, plan)| plan_targets(test, Some(plan), nodes))
                            .collect()
                    };
                    for field in ["max_running", "resources"] {
                        add(
                            key,
                            field,
                            setting_pointer(key, field, v.get(field).is_some()),
                            &v[field],
                            all_targets(),
                        );
                    }
                    if has_priority(v["priority"].as_array().map(Vec::len)) {
                        add(
                            key,
                            "priority",
                            format!("/{key}/priority"),
                            &json!({"priority":v["priority"]}),
                            all_targets(),
                        );
                    }
                    for (operation, claims) in v["claims"].as_object().unwrap() {
                        let affected: Vec<_> = r.claim_conflicts[operation]
                            .iter()
                            .map(String::as_str)
                            .collect();
                        let targets = r.filemap()["execution_plans"]
                            .as_object()
                            .unwrap()
                            .iter()
                            .filter(|(_, p)| {
                                plan_has_claim(&declared_names(&p["operations"]), &affected)
                            })
                            .flat_map(|(test, plan)| plan_targets(test, Some(plan), nodes))
                            .collect();
                        add(
                            "execution_claims",
                            operation,
                            format!("/{key}/claims/{}", escape(operation)),
                            claims,
                            targets,
                        );
                    }
                }
                InventoryRule::Plans => {
                    for (test, plan) in v.as_object().unwrap() {
                        let targets = plan_targets(test, Some(plan), nodes);
                        add(key, test, format!("/{key}/{}", escape(test)), plan, targets);
                    }
                }
                InventoryRule::ProjectEdges => {
                    for (index, edge) in v.as_array().unwrap().iter().enumerate() {
                        let id =
                            serde_json::to_string(&json!([edge["from"], edge["kind"], edge["to"]]))
                                .unwrap();
                        add(
                            key,
                            &id,
                            format!("/{key}/{index}"),
                            edge,
                            BTreeSet::from([
                                edge["from"].as_str().unwrap().into(),
                                edge["to"].as_str().unwrap().into(),
                            ]),
                        );
                    }
                }
                InventoryRule::CostModels => {
                    for (id, cost) in v.as_object().unwrap() {
                        let files = declaration_rows(&r.filemap()["files"], "cost");
                        let mut targets: BTreeSet<_> = matching_targets(&files, id)
                            .into_iter()
                            .map(|f| format!("file:{}", f["path"].as_str().unwrap()))
                            .collect();
                        let tests = declaration_rows(&r.filemap()["test_costs"], "cost");
                        targets.extend(
                            matching_targets(&tests, id)
                                .into_iter()
                                .map(|t| format!("test:{}", t["test"].as_str().unwrap())),
                        );
                        add(key, id, format!("/{key}/{}", escape(id)), cost, targets);
                    }
                }
                InventoryRule::Owners => {
                    for (index, owner) in v.as_array().unwrap().iter().enumerate() {
                        let id = owner.as_str().unwrap();
                        let files = declaration_rows(&r.filemap()["files"], "owner");
                        let targets = matching_targets(&files, id)
                            .into_iter()
                            .map(|f| format!("file:{}", f["path"].as_str().unwrap()))
                            .collect();
                        add(key, id, format!("/{key}/{index}"), owner, targets);
                    }
                }
                InventoryRule::Environment => {
                    for (index, input) in v["inputs"].as_array().unwrap().iter().enumerate() {
                        let id = input["id"].as_str().unwrap();
                        add(
                            "inputs",
                            id,
                            format!("/environment/inputs/{index}"),
                            input,
                            BTreeSet::from([format!("input:{id}")]),
                        );
                    }
                    let inherited_names = declared_names(&v["inherit"]);
                    let names: Vec<_> = inherited_names
                        .iter()
                        .copied()
                        .chain(v["values"].as_object().unwrap().keys().map(String::as_str))
                        .collect();
                    for name in crate::verified_graph::name_inventory(&names) {
                        let inherited = declares_name(&inherited_names, name);
                        let mut value = json!({"inherit":inherited,"value":v["values"].get(name)});
                        if let Some(effective) = effective_environment {
                            value["effective"] = json!(effective.get(name));
                        }
                        add(
                            "environment",
                            name,
                            format!("/{key}"),
                            &value,
                            BTreeSet::from([format!("environment:{name}")]),
                        );
                    }
                }
                InventoryRule::Field => {
                    add(
                        "fields",
                        key,
                        format!("/{}", escape(key)),
                        v,
                        BTreeSet::from([format!("file:{path}")]),
                    );
                }
            }
        }
    }
    out
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3793fdcf80f56860269ca8a4d6f10da4a61aa15a6c02720a7d4179f29da2231d Traverse Serde object keys and emit JSON Pointer tokens for the field_difference decision.
pub fn changed_fields(a: Option<&Value>, b: Option<&Value>, prefix: &str, out: &mut Vec<String>) {
    let objects = a
        .and_then(Value::as_object)
        .zip(b.and_then(Value::as_object));
    match field_difference(a == b, objects.is_some()) {
        FieldDifference::Equal => {}
        FieldDifference::Leaf => out.push(prefix.into()),
        FieldDifference::Members => {
            let (a, b) = objects.unwrap();
            for k in a.keys().chain(b.keys()).collect::<BTreeSet<_>>() {
                changed_fields(a.get(k), b.get(k), &format!("{prefix}/{}", escape(k)), out);
            }
        }
    }
}
