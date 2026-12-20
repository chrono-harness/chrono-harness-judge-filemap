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
    struct PackedInventory {
        gzip_hex: String,
        sha256: String,
    }

    // verus-boundary b467695545fd4dc7fb0a6a1f85187844332f686acee4c1500e02d19e248918ec Hash the complete ordered Serde maps before factoring or after reconstruction.
    fn inventory_hash(rows: &Rows, nodes: &Nodes) -> Result<String, String> {
        let mut hash = digest_io::IoWrapper(Sha256::new());
        serde_json::to_writer(&mut hash, &(rows, nodes)).map_err(|e| e.to_string())?;
        Ok(hex::encode(hash.0.finalize()))
    }

    // verus-boundary 46e9c696ff40b78f70dd1a91baa256f436a21a8a28367cce7092c125888374aa Factor BTreeMap file pairs selected by file_candidate and encode canonical Serde inventory bytes.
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
        if !complete_index(raw.len(), 0) {
            return Err("full inventory exceeds decoded bound".into());
        }
        let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
        std::io::Write::write_all(&mut encoder, &raw).map_err(|e| e.to_string())?;
        let packed = encoder.finish().map_err(|e| e.to_string())?;
        if !complete_index(add_cost(packed.len(), packed.len()), 0) {
            return Err("oversized full inventory".into());
        }
        let mut value = serde_json::to_value(impact).map_err(|e| e.to_string())?;
        let fields = value.as_object_mut().unwrap();
        fields.remove("records");
        fields.remove("nodes");
        value["full_inventory_v1"] = json!(PackedInventory {
            gzip_hex: hex::encode(packed),
            sha256
        });
        Ok(value)
    }

    // verus-boundary 0f74db1fc961f2a48ce494a9045475be867fe5a565e48a378183a2654623219d Rebuild typed maps from file templates, validating ordered_slots and charging target references before cloning.
    fn restore_inventory(mut data: Inventory) -> Result<(Rows, Nodes), String> {
        let mut targets: Vec<_> = slots(&mut data.rows).collect();
        let mut left = BOUND;
        for (path, (_, ids)) in &data.files {
            if !ids.is_empty() && !ordered_slots(ids) {
                return Err("invalid inventory slots".into());
            }
            let name = format!("file:{path}");
            let cost = target_cost(name.as_bytes());
            for &slot in ids {
                left = charge(left, cost, slot, targets.len())?;
                if !targets[slot].insert(name.clone()) {
                    return Err("duplicate inventory target".into());
                }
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

    // verus-boundary 92fb201f465cbcfc3340c42e92267a7c014fe82d08818877ddb8542c6a318bc4 Read bounded gzip from the judge wire and verify canonical_index and the reconstructed Serde inventory digest.
    fn unpack(packed: PackedInventory) -> Result<(Rows, Nodes), String> {
        if !complete_index(packed.gzip_hex.len(), 0) {
            return Err("oversized full inventory".into());
        }
        let bytes = hex::decode(packed.gzip_hex).map_err(|e| e.to_string())?;
        let mut decoder = GzDecoder::new(bytes.as_slice());
        let mut raw = Vec::new();
        decoder
            .by_ref()
            .take(BOUND as u64 + 1)
            .read_to_end(&mut raw)
            .map_err(|e| e.to_string())?;
        if !complete_index(raw.len(), decoder.into_inner().len()) {
            return Err("oversized full inventory or trailing gzip data".into());
        }
        let data: Inventory = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
        if !canonical_index(
            raw.len(),
            serde_json::to_vec(&data).map_err(|e| e.to_string())? == raw,
        ) {
            return Err("noncanonical full inventory".into());
        }
        let (rows, nodes) = restore_inventory(data)?;
        if !equal_text(&inventory_hash(&rows, &nodes)?, &packed.sha256) {
            return Err("full inventory digest mismatch".into());
        }
        Ok((rows, nodes))
    }

    // verus-boundary 81afdf8e46ac3169253fbf5887176578a0afaffe5b473fa65e4d5a3ccea51bef Dispatch Serde input by the full inventory marker, rejecting mixed representations before unpacking.
    pub fn decode_impact(mut value: Value) -> Result<Impact, serde_json::Error> {
        use serde::de::Error;
        let Some(packed) = value
            .as_object_mut()
            .and_then(|v| v.remove("full_inventory_v1"))
        else {
            return serde_json::from_value(value);
        };
        if ["inventory_sha256", "records", "nodes"]
            .iter()
            .any(|key| value.get(key).is_some())
        {
            return Err(serde_json::Error::custom("mixed full and inline inventory"));
        }
        value["records"] = json!({});
        value["nodes"] = json!({});
        let mut impact: Impact = serde_json::from_value(value)?;
        (impact.records, impact.nodes) =
            unpack(serde_json::from_value(packed)?).map_err(serde_json::Error::custom)?;
        Ok(impact)
    }

    /// Keep small results in their public form. Only the judge wire
    /// shares repeated targets. Ordinary Impact serialization expands all rows.
    // verus-boundary 9b3cb9e4b28dee2570a3b939e34e95f0af0a03373d900ff9ac45ae4816e7f099 Encode Serde rows and gzip bytes according to target_cost, add_cost, try_index and use_index.
    pub fn wire_impact(mut impact: Impact) -> Result<Value, String> {
        if full_index(impact.inventory_sha256.is_some(), impact.nodes.len()) {
            return pack_inventory(impact);
        }
        let bytes: usize = slots(&mut impact.records)
            .flat_map(|set| set.iter())
            .map(|target| target_cost(target.as_bytes()))
            .fold(0, add_cost);
        if !try_index(impact.inventory_sha256.is_some(), bytes) {
            return serde_json::to_value(impact).map_err(|e| e.to_string());
        }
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

    // verus-boundary 6f171eeea384908ef289a11b5f2520e9732d28b35ac8b0c49e782ee98bc99018 Read empty BTreeSet slots and insert decoded strings using ordered_slots and charge.
    fn restore(mut rows: Rows, index: BTreeMap<String, Vec<usize>>) -> Result<Rows, String> {
        let mut sets: Vec<_> = slots(&mut rows).collect();
        if sets.iter().any(|s| !s.is_empty()) {
            return Err("mixed inline and indexed targets".into());
        }
        let mut remaining = BOUND;
        for (target, ids) in index {
            if !ordered_slots(&ids) {
                return Err("invalid target slots".into());
            }
            let cost = target_cost(target.as_bytes());
            for id in ids {
                remaining = charge(remaining, cost, id, sets.len())?;
                sets[id].insert(target.clone());
            }
        }
        Ok(rows)
    }

    // verus-boundary 39ec78932607251d37b404482bcb6d15d802c48643445da93302f7cc47a6a05a Decode hex, gzip and Serde bytes, checking complete_index, canonical_index and equal_text on the record digest.
    fn expand(packed: Indexed) -> Result<Rows, String> {
        if !complete_index(packed.target_index_v1.len(), 0) {
            return Err("oversized target index".into());
        }
        let bytes = hex::decode(packed.target_index_v1).map_err(|e| e.to_string())?;
        let mut decoder = GzDecoder::new(bytes.as_slice());
        let mut raw = Vec::new();
        decoder
            .by_ref()
            .take(BOUND as u64 + 1)
            .read_to_end(&mut raw)
            .map_err(|e| e.to_string())?;
        if !complete_index(raw.len(), decoder.into_inner().len()) {
            return Err("oversized target index or trailing gzip data".into());
        }
        let index: BTreeMap<String, Vec<usize>> =
            serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
        if !canonical_index(
            index.len(),
            serde_json::to_vec(&index).map_err(|e| e.to_string())? == raw,
        ) {
            return Err("noncanonical target index".into());
        }
        let rows = restore(packed.rows, index)?;
        if !equal_text(&digest(&rows)?, &packed.records_sha256) {
            return Err("indexed record digest mismatch".into());
        }
        Ok(rows)
    }

    // verus-boundary 0c40b119a9c7806ca7f4dfb55e90139924e2d148c7f3cfbf47aa5dec76411cb1 Dispatch Serde deserialization by the JSON type of target_index_v1.
    pub fn decode_records<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Rows, D::Error> {
        use serde::de::Error;
        let value = Value::deserialize(d)?;
        if value["target_index_v1"].is_string() {
            expand(serde_json::from_value(value).map_err(D::Error::custom)?)
                .map_err(D::Error::custom)
        } else {
            serde_json::from_value(value).map_err(D::Error::custom)
        }
    }
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct Change {
    pub record: String,
    pub fields: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4beb940bd795e583345b969b95618c586dd1c588d59b15a127a68ed33cdcc7fc Encode JSON Pointer tokens with Rust string replacement.
pub fn escape(s: &str) -> String {
    s.replace('~', "~0").replace('/', "~1")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e6e03ea4cf284fe7ea17d6dffc85b6a560c4c207b012005465722b7cfea0059e Read operation strings or assign a stable index by Serde value equality.
fn observed_operation<'a>(value: &'a Value, others: &mut Vec<&'a Value>) -> PlanOperation<'a> {
    if let Some(name) = value.as_str() {
        return PlanOperation::Name(name);
    }
    let index = others
        .iter()
        .position(|item| *item == value)
        .unwrap_or_else(|| {
            others.push(value);
            others.len() - 1
        });
    PlanOperation::Other(index)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 772fc7b834b14e0d1f3a090c8ac1dd098adabea68a9cf521c8d010cf252f4a38 Decode plan actions and collect plan_owner_names into the target BTreeSet.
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
    let mut actions = Vec::new();
    if !operations.is_empty() {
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
    }
    plan_owner_names(definitions, &actions, &operations)
        .into_iter()
        .map(str::to_owned)
        .collect()
}
/// Argument vectors, plan sequences and launch priorities preserve semantic order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a2cdc04cf80f9e33189bbbb3a6d87e6222ded84024726ad2dc7425c4b3c00f65 Recode Serde arrays and objects, preserving ordered_array_field sequences.
fn normalize(v: &Value, key: &str) -> Value {
    match v {
        Value::Array(a) => {
            let mut a: Vec<_> = a.iter().map(|v| normalize(v, "")).collect();
            if !crate::verified_graph::ordered_array_field(key) {
                a.sort_by_cached_key(|v| serde_json::to_string(v).unwrap());
            }
            Value::Array(a)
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
// verus-boundary feab4ddfa70acf9d368eea975253f08be9439d52886474c1aa0ac544fc32b894 Decode the five registry JSON documents and emit records according to inventory_rule, file_locator, selected_aliases, plan_owner_names, matching_targets and plan_has_claim.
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
                        let target = match target_kind {
                            Some(kind) => format!("{kind}:{id}"),
                            None => format!("file:{path}"),
                        };
                        let mut targets = BTreeSet::from([target.clone()]);
                        // Artifact ownership is an explicit declaration. Changing/removing
                        // it affects that owner at each endpoint, without deriving any
                        // source directory, language or dependency from the output path.
                        if artifact_owners {
                            let owner = row["owner"].as_str().unwrap();
                            for prefix in ["project", "script"] {
                                let node = format!("{prefix}:{owner}");
                                if nodes.contains_key(&node) {
                                    targets.insert(node);
                                }
                            }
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
                        // Unit-wide settings such as the report destination affect every member.
                        add("units", unit, unit_pointer, &settings, targets);
                    }
                    for (operation, owners) in
                        v["shared_operations"].as_object().into_iter().flatten()
                    {
                        let mut targets = BTreeSet::new();
                        for owner in owners
                            .as_array()
                            .into_iter()
                            .flatten()
                            .filter_map(Value::as_str)
                        {
                            for test in v["units"][owner]["tests"]
                                .as_array()
                                .into_iter()
                                .flatten()
                                .filter_map(Value::as_str)
                            {
                                targets.extend(plan_targets(
                                    test,
                                    r.filemap()["execution_plans"].get(test),
                                    nodes,
                                ));
                            }
                        }
                        add(
                            "shared_operations",
                            operation,
                            format!("/execution_units/shared_operations/{}", escape(operation)),
                            owners,
                            targets,
                        );
                    }
                    for field in ["collection_limits", "report_path"] {
                        add(
                            "execution_units",
                            field,
                            if v.get(field).is_some() {
                                format!("/{key}/{field}")
                            } else {
                                format!("/{key}")
                            },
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
                            if v.get(field).is_some() {
                                format!("/{key}/{field}")
                            } else {
                                format!("/{key}")
                            },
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
