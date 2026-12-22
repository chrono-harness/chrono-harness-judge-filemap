//! Candidate FILEMAP impact policy. No operation execution, retirement or cost verdicts.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::RequiredTest;

verus! {
/// Do not start the dependent read after a failed prerequisite.
fn after_check<T, F: FnOnce() -> Result<T, String>>(
    check: Result<(), String>, run: F,
) -> (out: Result<T, String>)
    requires check is Ok ==> run.requires(()),
    ensures match check {
        Err(e) => out == Err(e),
        Ok(()) => run.ensures((), out),
    },
{
    check?;
    run()
}

/// Hash the original three tables before consuming any of them. On failure
/// none of the update callbacks needs to be callable.
fn scope_tables<R, N, E, H, W, FR, FN, FE>(
    records: R, nodes: N, edges: E, hash: H, write: W, trim_records: FR, trim_nodes: FN, trim_edges: FE,
) -> (out: Result<(), String>)
    where H: FnOnce(&R, &N, &E) -> Result<String, String>,
        W: FnOnce(String), FR: FnOnce(R), FN: FnOnce(N), FE: FnOnce(E),
    requires
        hash.requires((&records, &nodes, &edges)),
        forall|d: String| hash.ensures((&records, &nodes, &edges), Ok(d)) ==>
            write.requires((d,)) && trim_records.requires((records,))
            && trim_nodes.requires((nodes,)) && trim_edges.requires((edges,)),
    ensures match out {
        Err(e) => hash.ensures((&records, &nodes, &edges), Err(e)),
        Ok(()) => (exists|d: String| hash.ensures((&records, &nodes, &edges), Ok(d))
                && write.ensures((d,), ()))
            && trim_records.ensures((records,), ()) && trim_nodes.ensures((nodes,), ())
            && trim_edges.ensures((edges,), ()),
    },
{
    let digest = hash(&records, &nodes, &edges)?;
    write(digest);
    trim_records(records);
    trim_nodes(nodes);
    trim_edges(edges);
    Ok(())
}

fn reached_target<'a, K: Ord, F: Fn(&'a K) -> bool>(
    targets: &'a std::collections::BTreeSet<K>, reached: F,
) -> (found: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
        vstd::std_specs::btree::btree_set_wf(targets),
        forall|k: K| targets@.contains(k) ==> reached.requires((&k,)),
    ensures if found { exists|k: K| targets@.contains(k) && reached.ensures((&k,), true) }
        else { forall|k: K| targets@.contains(k) ==> reached.ensures((&k,), false) },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut iter = targets.iter();
    assert(vstd::std_specs::iter::IteratorSpec::remaining(&iter).unref().to_set() == targets@);
    loop
        invariant
            forall|k: K| targets@.contains(k) ==> reached.requires((&k,)),
            forall|k: K| vstd::std_specs::iter::IteratorSpec::remaining(&iter).unref().to_set().contains(k)
                ==> targets@.contains(k),
            forall|k: K| targets@.contains(k) ==>
                reached.ensures((&k,), false) || vstd::std_specs::iter::IteratorSpec::remaining(&iter).unref().to_set().contains(k),
        decreases vstd::std_specs::iter::IteratorSpec::remaining(&iter).len(),
    {
        let ghost rest = vstd::std_specs::iter::IteratorSpec::remaining(&iter);
        let Some(key) = iter.next() else {
            assert(rest.unref().to_set() =~= Set::<K>::empty());
            return false;
        };
        assert(rest.unref()[0] == *key);
        assert(rest.unref().to_set().contains(*key));
        assert(targets@.contains(*key));
        if reached(key) { return true; }
        proof {
            let tail = vstd::std_specs::iter::IteratorSpec::remaining(&iter);
            assert forall|k: K| rest.unref().contains(k) implies k == *key || tail.unref().contains(k) by {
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

/// An unscoped request keeps the original inventory intact.
fn project_impact<T, F: FnOnce(T) -> Result<T, String>>(
    scoped: bool, impact: T, project: F,
) -> (out: Result<T, String>)
    requires scoped ==> project.requires((impact,)),
    ensures if scoped { project.ensures((impact,), out) } else { out == Ok(impact) },
{
    if scoped { project(impact) } else { Ok(impact) }
}

fn emit_view<T>(forward: bool, view: T) -> (out: Option<T>)
    ensures out == if forward { Some(view) } else { None },
{
    if forward { Some(view) } else { None }
}

fn observed_facts<T, F: FnOnce(&T) -> bool>(facts: Option<T>, is_null: F) -> (out: Option<T>)
    requires facts matches Some(value) ==> is_null.requires((&value,)),
    ensures match facts {
        None => out is None,
        Some(value) => (out == Some(value) && is_null.ensures((&value,), false))
            || (out is None && is_null.ensures((&value,), true)),
    },
{
    match facts {
        Some(value) => if is_null(&value) { None } else { Some(value) },
        None => None,
    }
}

pub fn admit_native(expected: &str, actual: &str, pair: bool, env: bool)
    -> (result: Result<(), &'static str>)
    ensures result == if expected@.len() == 0 || expected@ != actual@ {
        Err("native registration request identity differs")
    } else if !pair { Err("native registration commit pair differs") }
    else if !env { Err("native registration environments are missing") } else { Ok(()) },
{
    if expected.is_empty() || expected != actual { Err("native registration request identity differs") }
    else if !pair { Err("native registration commit pair differs") }
    else if !env { Err("native registration environments are missing") }
    else { Ok(()) }
}

pub fn environment_result(error: Option<&String>) -> (out: Result<(),String>)
    ensures match error {
        None => out is Ok,
        Some(message) => out matches Err(e) && e@ == message@,
    },
{
    match error { None => Ok(()), Some(error) => Err(error.clone()) }
}

/// The public summary retains every requested test's node, in the original report order.
pub fn required_names(tests: Vec<RequiredTest>) -> (names: Vec<String>)
    ensures names@ == tests@.map_values(|test: RequiredTest| test.node),
{
    let mut names = Vec::new();
    for test in it:tests.into_iter()
        invariant names@ == it.seq().take(it.index()).map_values(|t: RequiredTest| t.node),
    {
        names.push(test.node);
    }
    names
}

pub fn evaluated_status(findings: usize) -> (status: &'static str)
    ensures status@ == if findings == 0 { "pass"@ } else { "fail"@ },
{
    if findings == 0 { "pass" } else { "fail" }
}
}
#[cfg(not(verus_keep_ghost))]
mod classification;
#[cfg(not(verus_keep_ghost))]
pub mod cost_inputs;
#[cfg(not(verus_keep_ghost))]
pub mod graph;
#[cfg(not(verus_keep_ghost))]
mod records;
/// Public change and finding types in FILEMAP impact evaluations.
#[cfg(not(verus_keep_ghost))]
mod request;
#[cfg(not(verus_keep_ghost))]
mod runtime;
#[cfg(not(verus_keep_ghost))]
mod strict_json;
#[allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
pub mod verified_graph;
#[cfg(not(verus_keep_ghost))]
mod workflow;
#[cfg(not(verus_keep_ghost))]
pub use request::Finding;
#[cfg(not(verus_keep_ghost))]
use request::Request;
#[cfg(not(verus_keep_ghost))]
pub use verified_graph::Delta;
#[cfg(not(verus_keep_ghost))]
pub mod registration;
#[cfg(not(verus_keep_ghost))]
use graph::{Closure, Edge, EdgeKind, Origin, Seed, UnionEdge};
#[cfg(not(verus_keep_ghost))]
pub use records::{Change, Record, RecordPair, decode_impact, wire_impact};
#[cfg(not(verus_keep_ghost))]
use registration::{Endpoint, NodeKind, NodeView, Views};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verified_graph::finding_origin;

#[cfg(not(verus_keep_ghost))]
struct CandidateTests<'a>(&'a BTreeMap<String, NodeView>);

#[cfg(not(verus_keep_ghost))]
impl verified_graph::CandidateTestLookup for CandidateTests<'_> {
    // verus-boundary 13d0ea29b37bd64b329311ffc2e548c0958b99181c60f6dbb873f7b9d050c5a4 Observe the decoded candidate node kind for candidate_test.
    fn is_test(&self, node: &str) -> bool {
        verified_graph::candidate_test(self.0.get(node).map(|row| row.kind))
    }
}

#[cfg(not(verus_keep_ghost))]
pub const IMPACT_SCHEMA: &str = "chrono-filemap-impact/v6";
/// Complete endpoint definitions; zero is absent, several are ambiguous.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct NodePair {
    pub base_definitions: Vec<NodeDefinition>,
    pub candidate_definitions: Vec<NodeDefinition>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct NodeDefinition {
    pub identity: String,
    pub value: Value,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct NodeAmbiguity {
    pub node: String,
    pub endpoint: String,
    pub definitions: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
pub use verified_graph::RequiredTest;
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct JudgeSelection {
    pub node: String,
    pub triggers: Vec<Edge>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct EdgeProblem {
    pub edge: Edge,
    pub endpoint: String,
    pub message: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct Impact {
    pub schema: String,
    pub workflow: Value,
    pub delta: Vec<Delta>,
    /// All declaration records, node definitions and union edges before scoped selection.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inventory_sha256: Option<String>,
    #[serde(deserialize_with = "records::decode_records")]
    pub records: BTreeMap<String, RecordPair>,
    pub changes: Vec<Change>,
    pub nodes: BTreeMap<String, NodePair>,
    pub edges: Vec<UnionEdge>,
    pub seed_causes: Vec<Seed>,
    pub closure: Closure,
    pub tests: Vec<String>,
    pub retired_tests: Vec<String>,
    pub required_tests: Vec<RequiredTest>,
    pub judges: Vec<JudgeSelection>,
    pub historical_context: Vec<EdgeProblem>,
    pub historical_ambiguities: Vec<NodeAmbiguity>,
    pub limits: Vec<String>,
}
/// Keep the witnesses a unit acts on. Offline collection repeats this operation
/// against its fixed endpoints, including the digest of the complete inventory.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4574582882d710fda1881f0e21cbcc586cd98da5822ec07df5429acf58dec51e Serialize the original Serde tables and apply scope_tables with reached_target, keep_record and native reached-key membership.
pub fn scope_impact(impact: &mut Impact) -> Result<(), String> {
    use sha2::{Digest, Sha256};

    let reached = &impact.closure.reached;
    scope_tables(
        &mut impact.records,
        &mut impact.nodes,
        &mut impact.edges,
        |records, nodes, edges| {
            let mut inventory = digest_io::IoWrapper(Sha256::new());
            serde_json::to_writer(&mut inventory, &(records, nodes, edges))
                .map_err(|error| error.to_string())?;
            Ok(hex::encode(inventory.0.finalize()))
        },
        |digest| impact.inventory_sha256 = Some(digest),
        |records| {
            let changes: BTreeSet<_> = impact.changes.iter().map(|change| &change.record).collect();
            records.retain(|id, pair| {
                let targets = |record: &Record| {
                    reached_target(&record.targets, |node| reached.contains_key(node))
                };
                verified_graph::keep_record(
                    changes.contains(id),
                    pair.base.as_ref().is_some_and(targets),
                    pair.candidate.as_ref().is_some_and(targets),
                )
            });
        },
        |nodes| nodes.retain(|node, _| reached.contains_key(node)),
        |edges| edges.retain(|row| reached.contains_key(&row.edge.from)),
    )
}

/// Decode the complete public impact before projecting fields used by projects and costs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d8a40e25cfae32011476a17f95da16509d18eaf49b20464a12d6e13d1e6d7380 Read and decode the public JSON impact using the host's Serde representation.
pub fn impact_summary(input: impl std::io::Read) -> Result<Value, serde_json::Error> {
    // The judge protocol hands its consumers a JSON value. Decode from that same
    // representation so a rejected field keeps the original Serde diagnostic.
    let value: Value = serde_json::from_reader(input)?;
    let impact = decode_impact(value)?;
    Ok(summarize(impact))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 264157f564d294f0302006ae34f79b0e543b8c81af3c4a2756a88cf70073227c Serialize ordered reached keys and required_names into the cost and project wire format.
fn summarize(impact: Impact) -> Value {
    json!({
        "schema": impact.schema,
        "delta": impact.delta,
        "reached": impact.closure.reached.into_keys().collect::<Vec<_>>(),
        "required_tests": required_names(impact.required_tests),
        "tests": impact.tests,
        "retired_tests": impact.retired_tests,
    })
}

/// Read explicit edges. Consistency adapters may consume this inventory; it
/// never discovers an input or creates an authoritative dependency.
#[cfg(not(verus_keep_ghost))]
// verus-boundary dc8ea678f96714d72bb2d2d6709b8b9bae7438127b786763de08d37d46b17676 Decode typed FILEMAP file and project edge JSON into a standard BTreeSet.
pub fn edges(r: &Endpoint) -> BTreeSet<Edge> {
    let mut out = BTreeSet::new();
    let mut add = |from: &str, e: &Value| {
        out.insert(Edge {
            from: from.into(),
            kind: serde_json::from_value(e["kind"].clone()).unwrap(),
            to: e["to"].as_str().unwrap().into(),
        });
    };
    for f in r.filemap()["files"].as_array().unwrap() {
        for e in f["edges"].as_array().unwrap() {
            add(&format!("file:{}", f["path"].as_str().unwrap()), e);
        }
    }
    for e in r.filemap()["project_edges"].as_array().unwrap() {
        add(e["from"].as_str().unwrap(), e);
    }
    out
}
/// Pure declaration-level impact. External input records are compared, not retained input bytes.
/// Callers must supply factual, complete DELTA; the judge entrypoint binds it to fixed Git objects.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 354c0a94dcabe41febe34b0e6b4b55b850d14a8f3552a682806be0f60c0d155b Adapt typed registrations to file_source and declares_edge, record and edge seeds, closure and report_tests. Encode findings and witnesses.
pub fn produce(
    views: &Views,
    delta: &[Delta],
    classification: Result<Value, String>,
) -> (Impact, Vec<Finding>) {
    let (base, candidate) = (&views.base, &views.candidate);
    let (an, bn) = (&base.nodes, &candidate.nodes);
    let environments = views.environments.as_ref();
    let a = records::inventory(base, an, environments.map(|p| &p[0]));
    let b = records::inventory(candidate, bn, environments.map(|p| &p[1]));
    let mut findings = vec![];
    let workflow = match classification
        .and_then(|changes| workflow::select(base, candidate, delta, [&a, &b], changes))
    {
        Ok(selection) => selection,
        Err(message) => {
            findings.push(Finding {
                code: verified_graph::classification_code(
                    message.split(':').next().unwrap_or_default(),
                )
                .into(),
                level: "error".into(),
                message,
                delta_refs: vec!["/request".into()],
                causes: vec![],
            });
            Value::Null
        }
    };
    let mut records = BTreeMap::new();
    let mut changes = vec![];
    let mut seeds = BTreeSet::new();
    verified_graph::insert_delta_seeds(&mut seeds, delta, &graph::JsonSeedId);
    for id in a.keys().chain(b.keys()).collect::<BTreeSet<_>>() {
        let av = a.get(id).map(|r| &r.record);
        let bv = b.get(id).map(|r| &r.record);
        let mut fields = vec![];
        records::changed_fields(av.map(|r| &r.value), bv.map(|r| &r.value), "", &mut fields);
        if verified_graph::register_record_change(
            &mut fields,
            &mut seeds,
            &graph::JsonSeedId,
            id,
            av.map(|r| (r.path.as_str(), r)),
            bv.map(|r| (r.path.as_str(), r)),
        ) {
            changes.push(Change {
                record: id.clone(),
                fields,
            });
        }
        records.insert(
            id.clone(),
            RecordPair {
                base: av.cloned(),
                candidate: bv.cloned(),
            },
        );
    }
    let declared_ae = edges(base);
    let declared_be = edges(candidate);
    let mut ae = declared_ae.clone();
    let mut be = declared_be.clone();
    ae.extend(workflow::edges(&workflow, "base"));
    be.extend(workflow::edges(&workflow, "candidate"));
    let edges = graph::union(&ae, &be);
    // Borrow each endpoint's file declarations only when a changed file edge needs them.
    let declarations = [base, candidate].map(|r| {
        std::cell::LazyCell::new(move || {
            r.filemap()["files"]
                .as_array()
                .unwrap()
                .iter()
                .flat_map(|file| {
                    let path = file["path"].as_str().unwrap();
                    file["edges"].as_array().unwrap().iter().map(move |row| {
                        (
                            path,
                            row["kind"].as_str().unwrap(),
                            row["to"].as_str().unwrap(),
                        )
                    })
                })
                .collect::<Vec<_>>()
        })
    });
    for e in edges.iter().filter_map(verified_graph::changed_edge) {
        let file = verified_graph::workflow_paths::file_source(
            e.from.strip_prefix("file:"),
            |side, path| {
                verified_graph::workflow_paths::declares_edge(
                    &declarations[side],
                    path,
                    e.kind.wire_name(),
                    &e.to,
                )
            },
        )
        .map(|p| format!("/records/filemap/files/{}", records::escape(p)));
        let reference = workflow::reference(&workflow, e, file);
        verified_graph::insert_edge_seeds(&mut seeds, &graph::JsonSeedId, e, &reference);
    }
    let seeds: Vec<_> = seeds.into_iter().collect();
    let closure = graph::closure_for_bound_roots(&edges, &seeds);
    let definitions = |view: Option<&NodeView>| {
        view.into_iter()
            .flat_map(|v| &v.definitions)
            .map(|d| NodeDefinition {
                identity: d.identity.clone(),
                value: d.value.clone(),
            })
            .collect()
    };
    let nodes = an
        .keys()
        .chain(bn.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|id| {
            (
                id.clone(),
                NodePair {
                    base_definitions: definitions(an.get(id)),
                    candidate_definitions: definitions(bn.get(id)),
                },
            )
        })
        .collect();
    // Stable impact keys identify seeds across endpoints. A wire finding points
    // into the fixed input that supplied its seed, including base-only records.
    let finding_reference = |seed: &Seed, endpoint: &str| -> String {
        if seed.reference.starts_with("/records/") {
            let rank = |record: &records::InputRecord| {
                finding_origin::record_rank(
                    delta,
                    &record.record.path,
                    record.record.targets.contains(&seed.node),
                )
            };
            let ((side, record), rank) = finding_origin::record_source(
                a.get(&seed.reference)
                    .map(|record| (("base", record), rank(record))),
                b.get(&seed.reference)
                    .map(|record| (("candidate", record), rank(record))),
                endpoint == "base",
            )
            .expect("seed has a record at one endpoint");
            return finding_origin::record_reference(
                rank,
                &record.record.path,
                side,
                &record.pointer,
            );
        }
        if let Some(row) = seed
            .reference
            .strip_prefix("/impact/workflow")
            .and_then(|pointer| workflow.pointer(pointer))
        {
            let side = row["endpoint"].as_str().unwrap();
            let pointer = row["pointer"].as_str().unwrap();
            let origin = if side == "base" { base } else { candidate };
            return finding_origin::workflow_reference(
                side,
                pointer,
                origin.workflow()["schema_version"].as_u64(),
                origin.original_schemas()["workflow"].1,
            );
        }
        seed.reference.clone() // direct DELTA path
    };
    let mut historical_context = vec![];
    let mut historical_ambiguities = vec![];
    for (endpoint, inventory) in [("base", an), ("candidate", bn)] {
        for (node, view) in inventory {
            use finding_origin::Ambiguity;
            let disposition = finding_origin::ambiguity(
                view.definitions.len(),
                endpoint == "base",
                views.repaired.contains(node),
                closure.reached.get(node),
            );
            if matches!(disposition, Ambiguity::Unique) {
                continue;
            }
            let ambiguity = NodeAmbiguity {
                node: node.clone(),
                endpoint: endpoint.into(),
                definitions: view
                    .definitions
                    .iter()
                    .map(|d| d.identity.clone())
                    .collect(),
            };
            if let Ambiguity::Reached(causes) = disposition {
                let cause = causes.first().unwrap();
                let seed = verified_graph::seed_by_id(&seeds, cause).unwrap();
                let path = closure.witness(cause, node).unwrap();
                let witness = finding_origin::witness(&seed.node, &path, None);
                findings.push(Finding {
                    code: "E_NODE_AMBIGUOUS".into(),
                    level: "error".into(),
                    message: format!(
                        "{endpoint}: ambiguous node {node}: {:?}",
                        ambiguity.definitions
                    ),
                    delta_refs: vec![finding_reference(seed, endpoint)],
                    causes: witness,
                });
            } else {
                historical_ambiguities.push(ambiguity);
            }
        }
    }
    for e in &edges {
        for (endpoint, inventory) in [("base", an), ("candidate", bn)] {
            if !finding_origin::on_endpoint(&e.origin, endpoint == "base") {
                continue;
            }
            let edge = &e.edge;
            // Workflow conditions refer to this DELTA's union of paths. A new or
            // deleted trigger can require tests declared at the other endpoint.
            // Ordinary FILEMAP edges retain their endpoint-local validation.
            let declared = if endpoint == "base" {
                &declared_ae
            } else {
                &declared_be
            };
            let from = verified_graph::source_view(
                inventory.get(&edge.from),
                declared.contains(edge),
                an.get(&edge.from),
                bn.get(&edge.from),
            );
            let to = inventory.get(&edge.to);
            if let Some(issue) = verified_graph::edge_problem(
                edge.kind,
                from.map(|node| node.kind),
                to.map(|node| node.kind),
            ) {
                let message = match issue {
                    finding_origin::EdgeProblem::MissingSource => {
                        format!("missing source node {}", edge.from)
                    }
                    finding_origin::EdgeProblem::MissingTarget => {
                        format!("missing target node {}", edge.to)
                    }
                    finding_origin::EdgeProblem::InvalidType => {
                        "invalid typed edge endpoints".to_owned()
                    }
                };
                let problem = EdgeProblem {
                    edge: edge.clone(),
                    endpoint: endpoint.into(),
                    message: message.clone(),
                };
                let reached = finding_origin::reached_edge(
                    closure.reached.get(&edge.from).map(|s| (&edge.from, s)),
                    closure.reached.get(&edge.to).map(|s| (&edge.to, s)),
                );
                if let Some(((node, causes), append_target)) = reached {
                    let cause = causes.first().unwrap();
                    let seed = verified_graph::seed_by_id(&seeds, cause).unwrap();
                    let path = closure.witness(cause, node).unwrap();
                    let witness = finding_origin::witness(
                        &seed.node,
                        &path,
                        append_target.then_some(&edge.to),
                    );
                    findings.push(Finding {
                        code: issue.code().into(),
                        level: "error".into(),
                        message: format!("{endpoint}: {message}: {edge:?}"),
                        delta_refs: vec![finding_reference(seed, endpoint)],
                        causes: witness,
                    });
                } else {
                    historical_context.push(problem);
                }
            }
        }
    }
    let selection = verified_graph::report_tests(&closure.traversed, &CandidateTests(bn));
    let mut judges: Vec<_> = candidate.judges()["judges"]
        .as_array()
        .unwrap()
        .iter()
        .map(|j| {
            let node = format!("judge:{}", j["id"].as_str().unwrap());
            JudgeSelection {
                triggers: verified_graph::target_edges(
                    &closure.traversed,
                    EdgeKind::JudgeTrigger,
                    &node,
                ),
                node,
            }
        })
        .collect();
    judges.sort_by(|a, b| a.node.cmp(&b.node));
    (
        Impact {
            schema: IMPACT_SCHEMA.into(),
            workflow,
            delta: delta.to_vec(),
            inventory_sha256: None,
            records,
            changes,
            nodes,
            edges,
            seed_causes: seeds,
            closure,
            tests: selection.current,
            retired_tests: selection.retired,
            required_tests: selection.required,
            judges,
            historical_context,
            historical_ambiguities,
            limits: vec![
                "Declaration impact only; no test execution, retirement approval or cost verdict"
                    .into(),
                "External input declaration changes are not retained input evidence".into(),
                if environments.is_some() {
                    "Retained effective environments compared; completeness remains unproven".into()
                } else {
                    "Declaration-only API: retained effective environment differences not evaluated"
                        .into()
                },
                "Actual input completeness and locality are unproven; unknown costs remain null"
                    .into(),
            ],
        },
        findings,
    )
}
/// Fixed semantic documents are consumed through the same full impact producer.
/// Declaration-level scheduling impact, before external SDK snapshots exist.
/// Final admission continues to use produce_for_request with actual validated inputs.
/// Query declaration-level test obligations from two fixed commits of this host.
#[cfg(not(verus_keep_ghost))]
// verus-boundary b4a697ed865fd3a81475b637bc22293a3c501bf12738e4e62572e2605268f601 Adapt Git and Registration to project_impact and scheduling_paths, then encode witnesses and observations.
pub fn endpoint_tests(root: &std::path::Path, input: impl std::io::Read) -> Result<Value, String> {
    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        config: String,
        base: String,
        candidate: String,
        #[serde(default)]
        scheduling: bool,
        #[serde(default)]
        witnesses: bool,
    }
    let query: Query = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let mut reader = runtime::Reader::open(
        root,
        json!({"mode":"config","config":query.config,"base":query.base,"candidate":query.candidate}),
    )?;
    let reply = registration::read(
        root,
        &mut reader,
        json!({"mode":"endpoints","base":query.base,"candidate":query.candidate,"config":query.config,"scheduling":query.scheduling}),
        [&query.base, &query.candidate],
        None,
        None,
    )?;
    let views = reply.views?;
    let delta = reader.delta()?;
    let changes = classification::for_endpoints(
        root,
        [&views.base, &views.candidate],
        &delta,
        &mut reader,
        None,
    )?;
    let (impact, findings) = produce(&views, &delta, changes);
    let impact = project_impact(query.witnesses, impact, |mut impact| {
        scope_impact(&mut impact)?;
        Ok(impact)
    })?;
    let mut result =
        json!({"tests":impact.tests,"retired_tests":impact.retired_tests,"findings":findings});
    if query.witnesses {
        result["witnesses"] = json!({
            "base": query.base,
            "candidate": query.candidate,
            "scheduling": query.scheduling,
            "impact": impact,
        });
    }
    if let Some(paths) = verified_graph::scheduling_paths(query.scheduling, &delta) {
        result["reached"] = json!(impact.closure.reached.keys().collect::<Vec<_>>());
        result["changed_paths"] = json!(paths);
        result["git_facts"] = registration::with_registration_facts(
            reader.observation()?,
            reply.position,
            reply.git_facts,
        )?;
    }
    reader.close()?;
    Ok(result)
}

/// Scheduling projects fixed endpoints. Collection projects the caller's validated
/// registration view and effective inputs, including historical conversion.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ed282186405b137d5212b6fd0ba65deba4f79973d3a18aa9dba61692b256659a Read fixed endpoints and Registration after require_collection, then encode selected tests and process facts.
pub fn collection_tests(
    root: &std::path::Path,
    input: impl std::io::Read,
) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        request: Value,
        migration: Option<Value>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let req = &Request::new(query.request)?;
    request::require_collection(
        req.candidate.root == root,
        req.scope.as_ref().and_then(|s| s["kind"].as_str()),
        false,
    )?;
    let mut reader = runtime::Reader::open(root, json!({"mode":"request","request":req.raw}))?;
    verify_request_endpoints(req, &mut reader)?;
    let reply = registration::read(
        root,
        &mut reader,
        json!({"mode":"collection","request":req.raw,"migration":query.migration}),
        [&req.base.commit, &req.candidate.commit],
        Some(&req.request_id),
        req.observations["environment"]["effective"]["PATH"].as_str(),
    )?;
    let views = reply.views?;
    let (impact, findings) = produce_for_request(req, &views, &mut reader)?;
    let git_facts = registration::with_registration_facts(
        reader.observation()?,
        reply.position,
        reply.git_facts,
    )?;
    reader.close()?;
    Ok(
        json!({"tests":impact.tests,"retired_tests":impact.retired_tests,"findings":findings,
        "reached":impact.closure.reached.keys().collect::<Vec<_>>(), "git_facts":git_facts}),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b63bc9d5050d02daad370cd8527a69de8410256bbe5955b4d10a19fd1d908b72 Read typed native views and Git facts after require_collection and admit_native, then encode the impact.
pub fn native_impact(root: &std::path::Path, input: impl std::io::Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        request: Value,
        native_request_id: String,
        registration: NativeRegistration,
    }
    #[derive(Deserialize)]
    struct NativeRegistration {
        request_id: String,
        commits: [String; 2],
        impact_views: Views,
    }
    let query: Query = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let req = Request::new(query.request)?;
    request::require_collection(
        req.candidate.root == root,
        req.scope.as_ref().and_then(|scope| scope["kind"].as_str()),
        true,
    )?;
    let registration = query.registration;
    admit_native(
        &query.native_request_id,
        &registration.request_id,
        registration::reply_commits_match(
            [&req.base.commit, &req.candidate.commit],
            Some((&registration.commits[0], &registration.commits[1])),
        ),
        registration.impact_views.environments.is_some(),
    )?;
    let mut reader = runtime::Reader::open(root, json!({"mode":"request","request":req.raw}))?;
    verify_request_endpoints(&req, &mut reader)?;
    let (impact, findings) = produce_for_request(&req, &registration.impact_views, &mut reader)?;
    let facts = reader.observation()?;
    reader.close()?;
    Ok(json!({"impact":records::wire_impact(impact)?,"findings":findings,"git_facts":facts}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 37deaaa224673a1fff1e5c015f187c39f323a711970fb0f958af4a48000a5914 Pass Mixed and environment reads to read_pair, then project_impact over the native scoped inventory.
fn produce_for_request(
    req: &Request,
    views: &Views,
    reader: &mut runtime::Reader,
) -> Result<(Impact, Vec<Finding>), String> {
    let path = req.observations["environment"]["effective"]["PATH"].as_str();
    let (changes, ()) = classification::policy::read_pair(
        classification::for_endpoints(
            &req.candidate.root,
            [&views.base, &views.candidate],
            &req.delta,
            reader,
            path,
        ),
        || environment_result(views.environment_error.as_ref()),
    )?;
    let (impact, findings) = produce(views, &req.delta, changes);
    let impact = project_impact(req.scope.is_some(), impact, |mut impact| {
        scope_impact(&mut impact)?;
        Ok(impact)
    })?;
    Ok((impact, findings))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9918c5cfe0bdaaa7339f46f2c72625193bc9ab6ea4e2b6a7f866d7f6d184f2c3 Read the request and encode finish_evaluation, observed_facts, evaluated_status and evaluation_code.
pub fn decision(input: impl std::io::Read) -> Result<Value, String> {
    let envelope: Value = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let req = Request::new(envelope["request"].clone())?;
    let mut outputs = serde_json::Map::new();
    let result = (|| {
        let mut reader = runtime::Reader::open(
            &req.candidate.root,
            json!({"mode":"request","request":req.raw}),
        )?;
        let mut remote = None;
        let result = evaluate(&req, &mut reader, &mut remote);
        let (position, remote) = remote.unwrap_or_default();
        let observation = reader
            .observation()
            .and_then(|local| registration::with_registration_facts(local, position, remote));
        let (facts, result) = request::finish_evaluation(observation, reader.close(), result);
        if let Some(facts) = observed_facts(facts, Value::is_null) {
            outputs.insert("git_facts".into(), facts);
        }
        result
    })();
    let (status, findings) = match result {
        Ok((impact, findings, view)) => {
            let status = evaluated_status(findings.len());
            outputs.insert("impact".into(), records::wire_impact(impact)?);
            if let Some(view) = view {
                outputs.insert("registration_view".into(), view);
            }
            (status, findings)
        }
        Err(message) => {
            let code =
                request::evaluation_code(message.split(':').next().unwrap_or_default()).to_owned();
            (
                "error",
                vec![Finding {
                    code,
                    message,
                    level: "error".into(),
                    delta_refs: vec!["/request".into()],
                    causes: vec![],
                }],
            )
        }
    };
    Ok(json!({"status":status,"findings":findings,"outputs":outputs}))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 354a9e4808dc1f361401084589fc35361a49e5279122719a7486a39c44138d8e Read Git trees through read_pair and only load the ordered DELTA through after_check for admit_delta.
fn verify_request_endpoints(req: &Request, reader: &mut runtime::Reader) -> Result<(), String> {
    let mut check = |side, expected: &str| -> Result<(), String> {
        verified_graph::admit_tree(expected, &reader.verify_tree(side)?)?;
        Ok(())
    };
    let trees = classification::policy::read_pair(check("base", &req.base.tree), || {
        check("candidate", &req.candidate.tree)
    });
    after_check(trees.map(|_| ()), || {
        verified_graph::admit_delta(&req.delta, &reader.delta()?)?;
        Ok(())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f4ed687c3de0360dfffaa2dcba64e33d1589d7756efdf976347e7ba03acb30e3 Adapt the request and Registration views to required_registration_view, forward_view and emit_view.
fn evaluate(
    req: &Request,
    reader: &mut runtime::Reader,
    remote_facts: &mut Option<(usize, Option<Value>)>,
) -> Result<(Impact, Vec<Finding>, Option<Value>), String> {
    let root = &req.candidate.root;
    verify_request_endpoints(req, reader)?;
    let reply = registration::read(
        root,
        reader,
        json!({"mode":"request","request":req.raw}),
        [&req.base.commit, &req.candidate.commit],
        Some(&req.request_id),
        req.observations["environment"]["effective"]["PATH"].as_str(),
    )?;
    *remote_facts = Some((reply.position, reply.git_facts));
    let mut views = reply.views?;
    let view = registration::required_registration_view(views.registration_view.take())?;
    let (impact, findings) = produce_for_request(req, &views, reader)?;
    let forward = registration::forward_view(
        req.raw["judge_id"].as_str(),
        &req.raw["prior_results"],
        views.candidate.judges(),
        &view,
    );
    Ok((impact, findings, emit_view(forward, view)))
}
