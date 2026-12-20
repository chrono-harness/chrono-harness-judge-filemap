//! Read the interpreted declarations that the installed registration judge owns.
#[cfg(verus_keep_ghost)]
use super::equal_text;
#[cfg(not(verus_keep_ghost))]
use crate::verified_graph::equal_text;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn compressed_view(bytes: &[u8]) -> (gzip: bool)
    ensures gzip == (bytes.len() >= 2 && bytes[0] == 31 && bytes[1] == 139),
{ bytes.len() >= 2 && bytes[0] == 31 && bytes[1] == 139 }

pub fn use_inherited(scheduling: bool, bound: bool) -> (use_env: bool)
    ensures use_env == (scheduling && bound),
{ scheduling && bound }

pub struct Consumer {
    pub producer: bool,
    pub complete: bool,
    pub direct: bool,
    pub shared: bool,
}

/// Omit the view only when a prior source exists, the producer is declared
/// and every direct consumer already names a source of that same view.
pub fn must_forward(has_source: bool, rows: &[Consumer]) -> (forward: bool)
    ensures !forward == (has_source
        && (exists|i:int| 0 <= i < rows.len() && #[trigger] rows[i].producer)
        && (forall|i:int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).complete
            && (rows[i].direct ==> rows[i].shared))),
{
    if !has_source { return true; }
    let mut found = false;
    for i in 0..rows.len()
        invariant found == (exists|j:int| 0 <= j < i && #[trigger] rows[j].producer),
            forall|j:int| 0 <= j < i ==> (#[trigger] rows[j]).complete
                && (rows[j].direct ==> rows[j].shared),
    {
        let row = &rows[i];
        if !row.complete || row.direct && !row.shared { return true; }
        found = found || row.producer;
    }
    !found
}

/// Accept exactly one complete view within the decoded byte budget.
pub fn view_fits(length: usize, limit: usize, trailing: usize) -> (ok: bool)
    ensures ok == (length <= limit && trailing == 0),
{
    length <= limit && trailing == 0
}

pub fn reply_commits_match(expected: [&str; 2], observed: Option<(&str, &str)>) -> (admitted: bool)
    ensures admitted == (match observed {
        Some((base, candidate)) => expected[0]@ == base@ && expected[1]@ == candidate@,
        None => false,
    }),
{
    match observed {
        Some((base, candidate)) => equal_text(expected[0], base) && equal_text(expected[1], candidate),
        None => false,
    }
}

pub fn required_registration_view<T>(view: Option<T>) -> (result: Result<T, &'static str>)
    ensures result == match view {
        Some(view) => Ok(view),
        None => Err("missing registration view"),
    },
{
    match view {
        Some(view) => Ok(view),
        None => Err("missing registration view"),
    }
}

/// A provider error takes precedence over missing scheduling or environment evidence.
pub enum ReplyFields { ProviderError, MissingFacts, EnvironmentConflict, Views }

pub fn reply_fields(provider_error: bool, scheduling: bool, facts: bool,
    bound: bool, environments: bool, environment_error: bool) -> (field: ReplyFields)
    ensures field == if provider_error { ReplyFields::ProviderError }
        else if scheduling && !facts { ReplyFields::MissingFacts }
        else if bound && environments == environment_error { ReplyFields::EnvironmentConflict }
        else { ReplyFields::Views },
{
    if provider_error { ReplyFields::ProviderError }
    else if scheduling && !facts { ReplyFields::MissingFacts }
    else if bound && environments == environment_error { ReplyFields::EnvironmentConflict }
    else { ReplyFields::Views }
}
}
#[cfg(not(verus_keep_ghost))]
use crate::NodeDefinition;
#[cfg(not(verus_keep_ghost))]
use crate::runtime::{Program, Reader};
#[cfg(not(verus_keep_ghost))]
use crate::verified_graph::registration_environment;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

verus! {
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq, Deserialize), serde(rename_all = "lowercase"))]
pub enum NodeKind {
    File,
    Project,
    Script,
    Input,
    Test,
    Judge,
    Tool,
    Environment,
    Operation,
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub struct NodeView {
    pub kind: NodeKind,
    pub definitions: Vec<NodeDefinition>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub struct FileOrigin {
    pub path: String,
    pub pointer: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub struct Endpoint {
    pub config: Value,
    pub effective_config_path: String,
    pub projects: Value,
    pub filemap: Value,
    #[serde(default)]
    pub file_origins: BTreeMap<String, FileOrigin>,
    pub judges: Value,
    pub workflow: Value,
    pub original_schemas: BTreeMap<String, (String, u64)>,
    pub nodes: BTreeMap<String, NodeView>,
    pub active_test_aliases: BTreeMap<String, BTreeSet<String>>,
    pub claim_conflicts: BTreeMap<String, BTreeSet<String>>,
}

#[cfg(not(verus_keep_ghost))]
impl Endpoint {
    // verus-boundary babdffa4bca8da01589229099d48d152bed26c4092448f7ccbe9edee150f4791 Borrow decoded JSON config.
    pub(crate) fn config(&self) -> &Value {
        &self.config
    }
    // verus-boundary 2f2404fdefd8a9ec71bf7e51e901eeb166d9c079ab89b8f09c34719e732c3b25 Borrow decoded projects JSON.
    pub(crate) fn projects(&self) -> &Value {
        &self.projects
    }
    // verus-boundary 7922d11fb99a658060b902a7811150ab9d554c19e5935939a1487ec65271baef Borrow decoded FILEMAP JSON.
    pub(crate) fn filemap(&self) -> &Value {
        &self.filemap
    }
    // verus-boundary 82567749251aed69f5ca717f44de4bfab776066a511251b6f8fa201f3461159e Borrow decoded judge JSON.
    pub(crate) fn judges(&self) -> &Value {
        &self.judges
    }
    // verus-boundary 255c63273aa381f1e645331f1ea40c64cdd0dcb6aca467eed1aa0a8ef20c8ced Borrow decoded workflow JSON.
    pub(crate) fn workflow(&self) -> &Value {
        &self.workflow
    }
    // verus-boundary 68287d69465f2b533c182e35e012cd78fc32090e36dd470469049c5a1a770114 Borrow the registered effective config path.
    pub(crate) fn effective_config_path(&self) -> &str {
        &self.effective_config_path
    }
    // verus-boundary 20041391c55a0b56a57a292d7fb15ad3c0cfc5267e30d8d8fca9bcd4900235c1 Borrow the original schema metadata map.
    pub(crate) fn original_schemas(&self) -> &BTreeMap<String, (String, u64)> {
        &self.original_schemas
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub struct Views {
    pub base: Endpoint,
    pub candidate: Endpoint,
    pub repaired: BTreeSet<String>,
    pub environments: Option<[BTreeMap<String, String>; 2]>,
    pub registration_view: Option<Value>,
    pub environment_error: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Reply {
    pub views: Result<Views, String>,
    pub git_facts: Option<Value>,
    pub position: usize,
}

/// The runner limits wire bytes. Bound the two expanded endpoint views separately.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 418ba6dce7ef7bc9b4037bc121fa2a0f054e795e2a3659bbc521176cc5ab589b Read bounded gzip or plain JSON using compressed_view and view_fits.
pub fn decode_view(bytes: Vec<u8>, limit: u32) -> Result<Vec<u8>, String> {
    use std::io::Read;
    let (json, trailing) = if compressed_view(&bytes) {
        let mut decoder = flate2::bufread::GzDecoder::new(bytes.as_slice());
        let mut result = Vec::new();
        decoder
            .by_ref()
            .take(u64::from(limit) + 1)
            .read_to_end(&mut result)
            .map_err(|e| format!("E_PROTOCOL: invalid impact view gzip: {e}"))?;
        (result, decoder.into_inner().len())
    } else {
        (bytes, 0)
    };
    if !view_fits(json.len(), limit as usize, trailing) {
        return Err("E_PROTOCOL: oversized impact view or trailing gzip data".into());
    }
    Ok(json)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fea0f92616aa11d8caf4787deb44b40a0e05e12ba68d06fcbf03594cd84756b5 Query fixed Git snapshots and Registration, then map reply_commits_match, request_id_matches and reply_fields to JSON.
pub(crate) fn read(
    root: &Path,
    reader: &mut Reader,
    operation: Value,
    commits: [&str; 2],
    request_id: Option<&str>,
    search_path: Option<&str>,
) -> Result<Reply, String> {
    let base = reader.snapshot("base")?;
    let candidate = reader.snapshot("candidate")?;
    let limits = candidate.values[&candidate.effective_path]["protocol"].clone();
    let originals = [base.originals, candidate.originals];
    let scheduling = operation["scheduling"] == true;
    let query =
        serde_json::to_vec(&serde_json::json!({"operation":operation,"originals":originals}))
            .map_err(|e| e.to_string())?;
    let (position, mut env) = {
        let facts = reader.observation()?;
        let position = facts["processes"].as_array().map_or(0, Vec::len);
        let inherited =
            use_inherited(scheduling, reader.bound).then(|| &facts["environment"]["inherited"]);
        let path = search_path
            .map(str::to_owned)
            .or_else(|| std::env::var("PATH").ok());
        (
            position,
            registration_environment::child_environment(path, inherited)?,
        )
    };
    let program = Program::resolve(root, "chrono-judge-registration", search_path)?;
    env.insert("CHRONO_IMPACT_VIEWS_GZIP".into(), "1".into());
    let output = program.run(root, "impact-views-v1", &env, &limits, &query)?;
    let output = decode_view(output, 256 * 1024 * 1024)?;
    let mut value: Value = crate::strict_json::parse(&output)?;
    let observed = value["commits"]
        .as_array()
        .and_then(|pair| match pair.as_slice() {
            [base, candidate] => Some((base.as_str()?, candidate.as_str()?)),
            _ => None,
        });
    if !reply_commits_match(commits, observed)
        || !crate::request::request_id_matches(
            request_id,
            value.get("request_id").map(Value::as_str),
        )
    {
        return Err("E_PROTOCOL: registration impact query identity".into());
    }
    let git_facts = value
        .as_object_mut()
        .and_then(|object| object.remove("git_facts"));
    let views = match reply_fields(
        value.get("error").is_some(),
        scheduling,
        git_facts.is_some(),
        request_id.is_some(),
        value.get("environments").is_some(),
        value.get("environment_error").is_some(),
    ) {
        ReplyFields::ProviderError => Err(value["error"]
            .as_str()
            .ok_or("invalid registration error")?
            .to_owned()),
        ReplyFields::MissingFacts => Err("missing registration scheduling Git facts".into()),
        ReplyFields::EnvironmentConflict => {
            Err("missing or conflicting registration environment result".into())
        }
        ReplyFields::Views => serde_json::from_value(value)
            .map_err(|e| format!("invalid registration impact view: {e}")),
    };
    Ok(Reply {
        views,
        git_facts,
        position,
    })
}

#[cfg(not(verus_keep_ghost))]
type Facts =
    crate::verified_graph::registration_trace::Reader<Value, serde_json::Map<String, Value>>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 41f4ee866fb3ba30e56670d2f8805c6905adc7c2451463daeb07eae6b3e1e647 Project the decoded JSON shape to a registration trace reader.
fn reader(value: Value) -> Facts {
    match value {
        Value::Null => Facts::Null,
        Value::Object(object) => Facts::Object(object),
        other => Facts::Other(other),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8a8556e05a8ba1752b5b6307caabebc45e3a02492c9e2faaaa463f0c2f47d9b7 Move the decoded JSON process array out of its Serde value.
fn processes(value: Value) -> Option<Vec<Value>> {
    match value {
        Value::Array(rows) => Some(rows),
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
impl crate::verified_graph::registration_trace::MergeError {
    // verus-boundary 8fed02da8033fd44117fdd81a1c40ce7d4f378020aae8d14b4d35ef3298e0ed7 Format the trace merge error for the Git facts protocol.
    fn diagnostic(self) -> String {
        use crate::verified_graph::registration_trace::MergeError::*;
        let reason = match self {
            UnboundLocal => "unbound local reader",
            UnboundRegistration => "unbound registration reader",
            MissingLocal => "missing local processes",
            MissingRegistration => "missing registration processes",
            DifferentBinding => "registration and FILEMAP bindings differ",
            InvalidLocal => "invalid local processes",
            InvalidRegistration => "invalid registration processes",
            MissingPrefix => "missing reader prefix",
        };
        format!("E_GIT_FACTS: {reason}")
    }
}

/// Insert the query's processes at the point it ran. Keep a single binding and original process order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bec1aa0ed14a69f5402f88c24ca8e0c0747ea8fe2c696a1bf9527ffcf4349efc Decode JSON process arrays and binding equality, then encode the select_readers and bind_traces results.
pub(crate) fn with_registration_facts(
    local: Value,
    at: usize,
    other: Option<Value>,
) -> Result<Value, String> {
    use crate::verified_graph::registration_trace::{Selection, bind_traces, select_readers};
    match select_readers(reader(local), other.map(reader)).map_err(|e| e.diagnostic())? {
        Selection::Original(Facts::Null) => Ok(Value::Null),
        Selection::Original(Facts::Other(value)) => Ok(value),
        Selection::Original(Facts::Object(map)) => Ok(Value::Object(map)),
        Selection::Bind(mut left, mut right) => {
            let local = left.remove("processes").map(processes);
            let registration = right.remove("processes").map(processes);
            let same_binding = local.is_some() && registration.is_some() && left == right;
            let merged =
                bind_traces(same_binding, local, at, registration).map_err(|e| e.diagnostic())?;
            left.insert("processes".into(), Value::Array(merged));
            Ok(Value::Object(left))
        }
    }
}

/// A successor can read an earlier identical view only across its own direct
/// dependency. Incomplete bindings retain the producing judge's original view.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 25aea79eaa4374b4245de7243b9986948f432834fb81f1711860799b8bb0c697 Observe matching JSON outputs and direct dependencies for must_forward.
pub fn forward_view(judge: Option<&str>, prior: &Value, judges: &Value, view: &Value) -> bool {
    let (Some(judge), Some(prior), Some(rows)) =
        (judge, prior.as_array(), judges["judges"].as_array())
    else {
        return true;
    };
    let sources: BTreeSet<_> = prior
        .iter()
        .filter(|row| row["outputs"].get("registration_view") == Some(view))
        .filter_map(|row| row["judge_id"].as_str())
        .collect();
    let consumers: Vec<_> = rows
        .iter()
        .map(|row| {
            let after = row["after"].as_array();
            Consumer {
                producer: row["id"] == judge,
                complete: row["id"].is_string()
                    && after.is_some_and(|list| list.iter().all(Value::is_string)),
                direct: after.is_some_and(|list| list.iter().any(|id| id == judge)),
                shared: after.is_some_and(|list| {
                    list.iter()
                        .filter_map(Value::as_str)
                        .any(|id| sources.contains(id))
                }),
            }
        })
        .collect();
    must_forward(!sources.is_empty(), &consumers)
}
