//! Lower explicit workflow test requirements to typed edges before execution.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{Edge, EdgeKind};

verus! {
/// Emit one test-execution edge for every pair, in path-major order.
pub fn requirement_edges(paths: &[String], tests: &[String]) -> (edges: Vec<Edge>)
    ensures edges.len() == paths.len() * tests.len(),
        forall|i:int,j:int| 0 <= i < paths.len() && 0 <= j < tests.len() ==> {
            let edge = #[trigger] edges@[i * tests.len() + j];
            &&& edge.from@ == paths[i]@
            &&& edge.to@ == tests[j]@
            &&& edge.kind == EdgeKind::TestExecution
        },
{
    let mut out = Vec::<Edge>::new();
    for i in 0..paths.len()
        invariant
            out.len() == i * tests.len(),
            forall|x:int,y:int| 0 <= x < i && 0 <= y < tests.len() ==> {
                let edge = #[trigger] out@[x * tests.len() + y];
                &&& edge.from@ == paths[x]@
                &&& edge.to@ == tests[y]@
                &&& edge.kind == EdgeKind::TestExecution
            },
    {
        for j in 0..tests.len()
            invariant i < paths.len(), out.len() == i * tests.len() + j,
                forall|x:int,y:int| 0 <= x <= i && 0 <= y < tests.len() && (x < i || y < j) ==> {
                    let edge = #[trigger] out@[x * tests.len() + y];
                    &&& edge.from@ == paths[x]@
                    &&& edge.to@ == tests[y]@
                    &&& edge.kind == EdgeKind::TestExecution
                },
        {
            out.push(Edge { from: paths[i].clone(), kind: EdgeKind::TestExecution, to: tests[j].clone() });
            assert forall|x:int,y:int| 0 <= x <= i && 0 <= y < tests.len() && (x < i || y <= j) implies {
                let edge = #[trigger] out@[x * tests.len() + y];
                &&& edge.from@ == paths[x]@
                &&& edge.to@ == tests[y]@
                &&& edge.kind == EdgeKind::TestExecution
            } by {
                if x < i {
                    assert(x * tests.len() + y < i * tests.len()) by (nonlinear_arith)
                        requires x < i, 0 <= y < tests.len();
                }
            }
        }
        assert(i * tests.len() + tests.len() == (i+1) * tests.len()) by (nonlinear_arith);
    }
    out
}

pub fn endpoint_matches(actual: Option<&str>, expected: &str) -> (same: bool)
    ensures same == (actual matches Some(s) && s@ == expected@),
{ match actual { Some(s) => s == expected, None => false } }

pub enum EdgeReference<T> {
    File(T),
    Workflow(usize),
    Project,
}

pub fn edge_reference<T, R: RequirementEdges>(file: Option<T>, rows: &[R], edge: &R)
    -> (out: EdgeReference<T>)
    ensures match out {
        EdgeReference::File(source) => file == Some(source),
        EdgeReference::Workflow(i) => file.is_none() && i < rows.len()
            && rows@[i as int].contains(edge)
            && forall|j: int| 0 <= j < i ==> !(#[trigger] rows@[j].contains(edge)),
        EdgeReference::Project => file.is_none()
            && forall|j: int| 0 <= j < rows.len() ==> !(#[trigger] rows@[j].contains(edge)),
    },
{
    if let Some(source) = file {
        return EdgeReference::File(source);
    }
    match first_requirement(rows, edge) {
        Some(i) => EdgeReference::Workflow(i),
        None => EdgeReference::Project,
    }
}

pub trait RequirementEdges: Sized {
    spec fn contains(&self, edge: &Self) -> bool;
    fn contains_edge(&self, edge: &Self) -> (present: bool)
        ensures present == self.contains(edge);
}
/// An edge may occur in several requirements, but its reference names the first declaring row.
pub fn first_requirement<R: RequirementEdges>(rows: &[R], edge: &R) -> (found: Option<usize>)
    ensures match found {
        Some(i) => i < rows.len() && rows@[i as int].contains(edge)
            && forall|j: int| 0 <= j < i ==> !(#[trigger] rows@[j].contains(edge)),
        None => forall|j: int| 0 <= j < rows.len() ==> !(#[trigger] rows@[j].contains(edge)),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), forall|j: int| 0 <= j < i ==> !(#[trigger] rows@[j].contains(edge)),
        decreases rows.len() - i,
    {
        if rows[i].contains_edge(edge) { return Some(i); }
        i += 1;
    }
    None
}
}
#[cfg(not(verus_keep_ghost))]
use crate::Delta;
#[cfg(not(verus_keep_ghost))]
use crate::registration::Endpoint;
#[cfg(not(verus_keep_ghost))]
use crate::verified_graph::workflow_paths;
#[cfg(not(verus_keep_ghost))]
use crate::{
    graph::{Edge, EdgeKind},
    records::InputRecord,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 67774036ec897dac5a83d6f47474349648282027414144bc0c96fc9170babb74 Read schema and stability declarations. Encode migration_rows in original order and the triggers selected by include_paths and integration_pair.
pub fn select(
    a: &Endpoint,
    b: &Endpoint,
    delta: &[Delta],
    records: [&BTreeMap<String, InputRecord>; 2],
    changes: Value,
) -> Result<Value, String> {
    let changed_paths: BTreeSet<_> = delta.iter().map(|d| d.path.as_str()).collect();
    let rule_paths: Vec<&str> = serde::Deserialize::deserialize(&changes["rule_paths"])
        .map_err(|e| format!("invalid classify-v1 rule paths: {e}"))?;
    if !workflow_paths::admit_rules(&changed_paths, &rule_paths) {
        return Err("classification returned a rule path outside DELTA".into());
    }
    let mut requirements = vec![];
    let mut triggers = BTreeSet::<&str>::new();
    let mut schema_transitions = vec![];
    for (role, (old_path, old_version)) in a.original_schemas() {
        let (new_path, new_version) = &b.original_schemas()[role];
        let paths = workflow_paths::schema_paths(
            old_path.as_str(),
            new_path.as_str(),
            *old_version,
            *new_version,
        );
        if !workflow_paths::include_paths(&mut triggers, &paths) {
            continue;
        }
        schema_transitions.push(json!({"registry":role,"before":{"path":old_path,"version":old_version},"after":{"path":new_path,"version":new_version}}));
        for (endpoint, r) in [("base", a), ("candidate", b)] {
            let migrations = r.workflow()["migrations"].as_array().unwrap();
            let rows: Vec<_> = migrations
                .iter()
                .enumerate()
                .map(|(i, m)| {
                    (
                        i,
                        m["from_version"].as_u64(),
                        m["to_version"].as_u64(),
                        m.get("test").is_some(),
                    )
                })
                .collect();
            for i in workflow_paths::migration_rows(*old_version, *new_version, &rows) {
                requirements.push(requirement(
                    endpoint,
                    r.config()["registries"]["workflow"].as_str().unwrap(),
                    &format!("/migrations/{i}/test"),
                    "schema-migration",
                    &paths,
                    &json!([migrations[i]["test"]]),
                ));
            }
        }
    }
    for (endpoint, r) in [("base", a), ("candidate", b)] {
        let path = r.config()["registries"]["workflow"].as_str().unwrap();
        for (i, row) in r.workflow()["stability"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
        {
            let record = format!(
                "/records/workflow/stability/{}",
                crate::records::escape(row["id"].as_str().unwrap())
            );
            let observed = |side: usize| {
                records[side]
                    .get(&record)
                    .map(|r| (r.record.path.as_str(), &r.record.value))
            };
            let changed =
                workflow_paths::stability_changed(observed(0), observed(1), |a, b| a == b);
            let declared: Vec<&str> = serde::Deserialize::deserialize(&row["paths"]).unwrap();
            let paths = workflow_paths::stability_paths(&changed_paths, &declared, path, changed);
            if !workflow_paths::include_paths(&mut triggers, &paths) {
                continue;
            }
            requirements.push(requirement(
                endpoint,
                path,
                &format!("/stability/{i}"),
                "stability",
                &paths,
                &row["tests"],
            ));
        }
    }
    let integration = workflow_paths::integration_pair(
        &mut triggers,
        a.workflow()["semantic_changes_require_integration"] == true,
        b.workflow()["semantic_changes_require_integration"] == true,
        &rule_paths,
        [("base", a), ("candidate", b)],
    );
    let required = integration.is_some();
    if let Some(endpoints) = integration {
        for (endpoint, r) in endpoints {
            requirements.push(requirement(
                endpoint,
                r.config()["registries"]["workflow"].as_str().unwrap(),
                "/integration/tests",
                "integration",
                &triggers,
                &r.workflow()["integration"]["tests"],
            ));
        }
    }
    Ok(
        json!({"schema":"chrono-workflow-selection/v1","integration_required":required,
        "rule_changes":changes,"trigger_paths":triggers,"requirements":requirements,"schema_transitions":schema_transitions,
        "certification":"not performed; this output selects declared tests only"}),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3964806061d5572706b24334f489a3f908815a3608c297490e276390d1230d8c Encode requirement_edges with the original endpoint, paths, tests and source pointer.
fn requirement(
    endpoint: &str,
    registry: &str,
    pointer: &str,
    reason: &str,
    paths: &BTreeSet<&str>,
    tests: &Value,
) -> Value {
    let tests: BTreeSet<_> = tests
        .as_array()
        .unwrap()
        .iter()
        .map(|t| format!("test:{}", t.as_str().unwrap()))
        .collect();
    let sources: Vec<_> = paths.iter().map(|p| format!("file:{p}")).collect();
    let tests: Vec<_> = tests.into_iter().collect();
    let edges = requirement_edges(&sources, &tests);
    json!({"endpoint":endpoint,"registry":registry,"pointer":pointer,"reason":reason,"trigger_paths":paths,"tests":tests,"edges":edges})
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 121589ce34e0ee159431fed359c8eda9f0855957fcb25322a8113f51ef919c45 Deserialize requirement edges for endpoint_matches rows.
pub fn edges(selection: &Value, endpoint: &str) -> BTreeSet<Edge> {
    selection["requirements"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|r| endpoint_matches(r["endpoint"].as_str(), endpoint))
        .flat_map(|r| r["edges"].as_array().unwrap())
        .map(|e| serde_json::from_value(e.clone()).unwrap())
        .collect()
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b36153668e938b5ad2ca47e0d57625ec172e6a5f87d6907ccd5fac839821f240 Format a JSON Pointer from the edge_reference decision.
pub fn reference(selection: &Value, edge: &Edge, file: Option<String>) -> String {
    let rows = selection["requirements"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    match edge_reference(file, rows, &serde_json::to_value(edge).unwrap()) {
        EdgeReference::File(source) => source,
        EdgeReference::Workflow(i) => format!("/impact/workflow/requirements/{i}"),
        EdgeReference::Project => format!(
            "/records/filemap/project_edges/{}",
            crate::records::escape(
                &serde_json::to_string(&json!([edge.from, edge.kind, edge.to])).unwrap()
            )
        ),
    }
}

#[cfg(not(verus_keep_ghost))]
impl RequirementEdges for Value {
    // verus-boundary 5ee7a338d9d2010215fb1fce69da5ef082d7134f2ee8706e860a98909c449f11 Observe Serde JSON equality on the declared edge array.
    fn contains_edge(&self, edge: &Self) -> bool {
        self["edges"].as_array().unwrap().contains(edge)
    }
}
