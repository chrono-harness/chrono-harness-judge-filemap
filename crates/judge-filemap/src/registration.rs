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

/// Incomplete top-level bindings cannot establish that the view is already shared.
fn forward_if_needed<J, P, R, F: FnOnce(J, P, R) -> bool>(
    judge: Option<J>, prior: Option<P>, rows: Option<R>, decide: F,
) -> (forward: bool)
    requires judge is Some && prior is Some && rows is Some
        ==> decide.requires((judge.unwrap(), prior.unwrap(), rows.unwrap())),
    ensures match (judge, prior, rows) {
        (Some(j), Some(p), Some(r)) => decide.ensures((j,p,r), forward),
        _ => forward,
    },
{
    match (judge, prior, rows) {
        (Some(j), Some(p), Some(r)) => decide(j,p,r),
        _ => true,
    }
}

pub struct Consumer {
    pub producer: bool,
    pub complete: bool,
    pub direct: bool,
    pub shared: bool,
}

pub(crate) fn source_id(id: Option<&str>, same_view: bool) -> (source: Option<&str>)
    ensures source == if same_view { id } else { None },
{
    if same_view { id } else { None }
}

/// The native set supplies membership in the prior sources for each parent.
pub(crate) fn consumer(judge: &str, id: Option<&str>, parents: Option<&[(Option<&str>, bool)]>)
    -> (row: Consumer)
    ensures
        row.producer == (id matches Some(name) && name@ == judge@),
        row.complete == (id is Some && (parents matches Some(list)
            && forall|i:int| 0 <= i < list.len() ==> (#[trigger] list[i]).0 is Some)),
        row.direct == (parents matches Some(list) && exists|i:int| 0 <= i < list.len()
            && ((#[trigger] list[i]).0 matches Some(name) && name@ == judge@)),
        row.shared == (parents matches Some(list) && exists|i:int| 0 <= i < list.len()
            && (#[trigger] list[i]).0 is Some && list[i].1),
{
    let producer = match id { Some(name) => equal_text(name, judge), None => false };
    let Some(list) = parents else {
        return Consumer { producer, complete: false, direct: false, shared: false };
    };
    let mut complete = id.is_some();
    let mut direct = false;
    let mut shared = false;
    for i in 0..list.len()
        invariant
            complete == (id is Some && forall|j:int| 0 <= j < i ==> (#[trigger] list[j]).0 is Some),
            direct == (exists|j:int| 0 <= j < i && ((#[trigger] list[j]).0 matches Some(name) && name@ == judge@)),
            shared == (exists|j:int| 0 <= j < i && (#[trigger] list[j]).0 is Some && list[j].1),
    {
        match list[i].0 {
            Some(name) => {
                direct = direct || equal_text(name, judge);
                shared = shared || list[i].1;
            },
            None => complete = false,
        }
    }
    Consumer { producer, complete, direct, shared }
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

pub(crate) fn bounded_view(decoded: Result<(Vec<u8>, usize), String>, limit: usize)
    -> (out: Result<Vec<u8>, String>)
    ensures match decoded {
        Err(e) => out == Err(e),
        Ok((bytes, trailing)) => if bytes.len() <= limit && trailing == 0 {
            out == Ok(bytes)
        } else { out matches Err(e) && e@ == "E_PROTOCOL: oversized impact view or trailing gzip data"@ },
    },
{
    let (bytes, trailing) = decoded?;
    if !view_fits(bytes.len(), limit, trailing) {
        return Err("E_PROTOCOL: oversized impact view or trailing gzip data".to_owned());
    }
    Ok(bytes)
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

/// Protocol errors discard the entire reply. A provider or view error
/// remains paired with the observations of the authenticated query.
pub(crate) fn receive_views<T, V, F: FnOnce() -> Result<V, String>>(
    commits: bool, request: bool, error: Option<Option<String>>, facts: Option<T>,
    scheduling: bool, bound: bool, environments: bool, environment_error: bool, decode: F,
) -> (out: Result<(Option<T>, Result<V, String>), &'static str>)
    requires commits && request && error is None && (!scheduling || facts is Some)
        && (!bound || environments != environment_error) ==> decode.requires(()),
    ensures
        if !commits || !request {
            out == Err("E_PROTOCOL: registration impact query identity")
        } else if error == Some(None) {
            out == Err("invalid registration error")
        } else {
            out matches Ok((observed, result)) && observed == facts && match error {
                Some(Some(message)) => result == Err(message),
                Some(None) => false,
                None => if scheduling && facts is None {
                    result matches Err(e) && e@ == "missing registration scheduling Git facts"@
                } else if bound && environments == environment_error {
                    result matches Err(e) && e@ == "missing or conflicting registration environment result"@
                } else { decode.ensures((), result) },
            }
        },
{
    if !commits || !request {
        return Err("E_PROTOCOL: registration impact query identity");
    }
    let views = match reply_fields(error.is_some(), scheduling, facts.is_some(),
        bound, environments, environment_error) {
        ReplyFields::ProviderError => match error.unwrap() {
            Some(message) => Err(message),
            None => return Err("invalid registration error"),
        },
        ReplyFields::MissingFacts => Err("missing registration scheduling Git facts".to_owned()),
        ReplyFields::EnvironmentConflict =>
            Err("missing or conflicting registration environment result".to_owned()),
        ReplyFields::Views => decode(),
    };
    Ok((facts, views))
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
// verus-boundary aefa97a0c5c35f89f733276a61b54b6de5047f171f0bdcf577e855f94835d010 Read plain data or bounded gzip through compressed_view and pass bytes and trailing length to bounded_view.
pub fn decode_view(bytes: Vec<u8>, limit: u32) -> Result<Vec<u8>, String> {
    use std::io::Read;
    let decoded = if compressed_view(&bytes) {
        let mut decoder = flate2::bufread::GzDecoder::new(bytes.as_slice());
        let mut result = Vec::new();
        decoder
            .by_ref()
            .take(u64::from(limit) + 1)
            .read_to_end(&mut result)
            .map(|_| (result, decoder.into_inner().len()))
            .map_err(|e| format!("E_PROTOCOL: invalid impact view gzip: {e}"))
    } else {
        Ok((bytes, 0))
    };
    bounded_view(decoded, limit as usize)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4bc10471e8515bcd5c38b4658959a4081510a5965b1577274b037b117cbfa544 Read Git snapshots and the environment before program lookup via read_pair. Pass Registration JSON fields to receive_views.
pub(crate) fn read(
    root: &Path,
    reader: &mut Reader,
    operation: Value,
    commits: [&str; 2],
    request_id: Option<&str>,
    search_path: Option<&str>,
) -> Result<Reply, String> {
    let (base, candidate) =
        crate::classification::policy::read_pair(reader.snapshot("base"), || {
            reader.snapshot("candidate")
        })?;
    let limits = candidate.values[&candidate.effective_path]["protocol"].clone();
    let originals = [base.originals, candidate.originals];
    let scheduling = operation["scheduling"] == true;
    let query =
        serde_json::to_vec(&serde_json::json!({"operation":operation,"originals":originals}))
            .map_err(|e| e.to_string())?;
    let (position, environment) = {
        let facts = reader.observation()?;
        let position = facts["processes"].as_array().map_or(0, Vec::len);
        let inherited =
            use_inherited(scheduling, reader.bound).then(|| &facts["environment"]["inherited"]);
        let path = search_path
            .map(str::to_owned)
            .or_else(|| std::env::var("PATH").ok());
        (
            position,
            registration_environment::child_environment(path, inherited),
        )
    };
    let (mut env, program) = crate::classification::policy::read_pair(environment, || {
        Program::resolve(root, "chrono-judge-registration", search_path)
    })?;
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
    let pair = reply_commits_match(commits, observed);
    let request =
        crate::request::request_id_matches(request_id, value.get("request_id").map(Value::as_str));
    let git_facts = value
        .as_object_mut()
        .and_then(|object| object.remove("git_facts"));
    let (git_facts, views) = receive_views(
        pair,
        request,
        value.get("error").map(|e| e.as_str().map(str::to_owned)),
        git_facts,
        scheduling,
        request_id.is_some(),
        value.get("environments").is_some(),
        value.get("environment_error").is_some(),
        || {
            serde_json::from_value(value)
                .map_err(|e| format!("invalid registration impact view: {e}"))
        },
    )?;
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
// verus-boundary 8d2ec37ae5039ccdc552cc3bb95d95495f8d758007a6fb2db236ff17a5cac194 Project JSON bindings and prior set membership for forward_if_needed, source_id, consumer and must_forward.
pub fn forward_view(judge: Option<&str>, prior: &Value, judges: &Value, view: &Value) -> bool {
    forward_if_needed(
        judge,
        prior.as_array(),
        judges["judges"].as_array(),
        |judge, prior, rows| {
            let sources: BTreeSet<_> = prior
                .iter()
                .filter_map(|row| {
                    source_id(
                        row["judge_id"].as_str(),
                        row["outputs"].get("registration_view") == Some(view),
                    )
                })
                .collect();
            let mut parents = Vec::new();
            let consumers: Vec<_> = rows
                .iter()
                .map(|row| {
                    let after = row["after"].as_array().map(|list| {
                        parents.clear();
                        parents.extend(list.iter().map(|value| {
                            let id = value.as_str();
                            (id, id.is_some_and(|name| sources.contains(name)))
                        }));
                        parents.as_slice()
                    });
                    consumer(judge, row["id"].as_str(), after)
                })
                .collect();
            must_forward(!sources.is_empty(), &consumers)
        },
    )
}
