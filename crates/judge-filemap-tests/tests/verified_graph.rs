//! Independent boundaries for the executable graph search and its contract.
#![allow(unexpected_cfgs)]
#[rustfmt::skip]
#[path = "../../../.chrono-harness/ci/host_adapters.rs"]
mod host_adapters;

#[cfg(verus_keep_ghost)]
#[path = "../../judge-filemap/src/verified_graph.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_judge_filemap::verified_graph as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn compact_index_limits_and_restore_errors() {
    use policy::target_policy::*;
    expect(matches!(closure_payload(Some(7u8), true, false, false), Ok(Some(7))));
    expect(closure_payload(Some(7u8), false, false, false).is_err());
    expect(closure_payload(Some(7u8), true, true, false).is_err());
    expect(closure_payload(Some(7u8), true, false, true).is_err());
    expect(matches!(closure_payload::<u8>(None, false, true, false), Ok(None)));
    expect(!try_index(false, BOUND));
    expect(!try_index(true, 1048575));
    expect(try_index(true, 1048576));
    expect(try_index(true, BOUND));
    expect(!try_index(true, add_cost(BOUND, 1)));
    expect(!use_index(1000, 10, 276));
    expect(use_index(BOUND, 10, 277));
    expect(!use_index(BOUND + 1, 10, 277));
    expect(!use_index(0, usize::MAX, 277));
    expect(!ordered_slots(&[]));
    expect(ordered_slots(&[0usize, 3, 5]));
    expect(!ordered_slots(&[0usize, 3, 3]));
    expect(!ordered_slots(&[2usize, 1]));
    expect(matches!(charge(5, 5, 0, 1), Ok(0)));
    match charge(4, 5, 1, 1) {
        Err(e) => expect(e == "expanded targets exceed bound"),
        Ok(_) => expect(false),
    }
    match charge(5, 5, 1, 1) {
        Err(e) => expect(e == "missing target slot"),
        Ok(_) => expect(false),
    }
    expect(complete_index(BOUND, 0));
    expect(!complete_index(BOUND, 1));
    expect(!canonical_index(0, true));
    expect(!canonical_index(1, false));
    expect(canonical_index(1, true));
    proof { reveal_with_fuel(json_cost, 6); }
    expect(target_cost(&[0u8, 10, 34, 92, 127]) == 16);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn transport_and_consumer_boundaries() {
    use policy::{Consumer, Output, command_output, compressed_view, must_forward, terminated};
    expect(compressed_view(&[31u8,139]));
    expect(!compressed_view(&[31u8]));
    expect(!terminated(&[]));
    expect(terminated(&[123u8,125,10]));
    let bytes = [65u8,66,67];
    expect(matches!(command_output(&bytes,2,0,0), Output::Invalid));
    match command_output(&bytes,2,1,1) {
        Output::Failure(raw) => { expect(raw.len() == 1); expect(raw[0] == 67); }
        _ => expect(false),
    }
    match command_output(&bytes,2,1,0) {
        Output::Success(raw) => { expect(raw.len() == 2); expect(raw[1] == 66); }
        _ => expect(false),
    }
    let producer = Consumer {producer:true, complete:true, direct:false, shared:false};
    let dependent = Consumer {producer:false, complete:true, direct:true, shared:true};
    let mut rows = [producer,dependent];
    let complete = rows.as_slice();
    assert(complete[0].producer);
    assert forall|i:int| 0 <= i < complete.len() implies (#[trigger] complete[i]).complete
        && (complete[i].direct ==> complete[i].shared) by {
        assert(i == 0 || i == 1);
    }
    expect(!must_forward(true,complete));
    expect(must_forward(false,complete));
    rows[1].shared = false;
    let broken = rows.as_slice();
    assert(broken[1].direct && !broken[1].shared);
    expect(must_forward(true,broken));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn source_and_record_cases() {
    use policy::{edge_problem, EdgeKind, NodeKind, finding_origin::EdgeProblem};
    expect(matches!(edge_problem(EdgeKind::Compile,None,None),Some(EdgeProblem::MissingSource)));
    expect(matches!(edge_problem(EdgeKind::Compile,Some(NodeKind::File),None),Some(EdgeProblem::MissingTarget)));
    expect(matches!(edge_problem(EdgeKind::Compile,Some(NodeKind::File),Some(NodeKind::Test)),Some(EdgeProblem::InvalidType)));
    expect(edge_problem(EdgeKind::TestExecution,Some(NodeKind::Input),Some(NodeKind::Test)).is_none());
    expect(policy::source_view(None, true, Some(1u8), Some(2)).is_none());
    expect(matches!(policy::source_view(None, false, Some(1u8), Some(2)),Some(1)));
    expect(matches!(policy::source_view(Some(3u8), false, Some(1), Some(2)),Some(3)));
    expect(matches!(policy::source_view(None, false, None, Some(2u8)),Some(2)));
    expect(policy::keep_record(true,false,false));
    expect(policy::keep_record(false,true,false));
    expect(policy::keep_record(false,false,true));
    expect(!policy::keep_record(false,false,false));
    expect(!policy::candidate_test(Some(policy::NodeKind::Project)));
    expect(policy::candidate_test(Some(policy::NodeKind::Test)));
}

proof fn plan_fixture_owners(actions: Seq<policy::PlanAction>, ops: Seq<policy::PlanOperation>)
    requires actions.len() == 5, ops.len() == 3,
        actions[0].role == policy::EndpointRole::Script, actions[2].role == policy::EndpointRole::Project,
        actions[1].owner == actions[0].owner, actions[3].role == policy::EndpointRole::Test,
        policy::same_operation(actions[0].operation, ops[0]), policy::same_operation(actions[2].operation, ops[1]),
        forall|j: int| 0 <= j < ops.len() ==> !policy::same_operation(actions[4].operation, #[trigger] ops[j]),
    ensures policy::action_owners(actions, ops, 5) == set![actions[0].owner.spec_bytes(), actions[2].owner.spec_bytes()],
{
    use policy::action_owners;
    assert forall|key: Seq<u8>| action_owners(actions, ops, 5).contains(key) ==
        (key == actions[0].owner.spec_bytes() || key == actions[2].owner.spec_bytes()) by {
        policy::action_owners_membership(actions, ops, 5, key);
        if key == actions[0].owner.spec_bytes() {
            assert(policy::same_operation(actions[0].operation, ops[0]));
        } else if key == actions[2].owner.spec_bytes() {
            assert(policy::same_operation(actions[2].operation, ops[1]));
        } else if action_owners(actions, ops, 5).contains(key) {
            let i = choose|i: int| 0 <= i < 5 && actions[i].owner.spec_bytes() == key
                && (actions[i].role == policy::EndpointRole::Project || actions[i].role == policy::EndpointRole::Script)
                && exists|j: int| 0 <= j < ops.len() && policy::same_operation(actions[i].operation, ops[j]);
            if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else { assert(i == 4); }
        }
    }
    assert(action_owners(actions, ops, 5) =~= set![actions[0].owner.spec_bytes(), actions[2].owner.spec_bytes()]);
}

/// Two definitions, a repeated script action, a project action, a non-owner and a missed name.
#[cfg(verus_keep_ghost)]
fn plan_owner_boundaries() {
    use policy::{EndpointRole::*, PlanAction, PlanOperation::*, name_members, plan_owner_names};
    let ops = [Name("prepare"), Name("finish"), Name("finish")];
    let actions = [
        PlanAction { owner: "script:pre", role: Script, operation: Name("prepare") },
        PlanAction { owner: "script:pre", role: Script, operation: Name("finish") },
        PlanAction { owner: "project:run", role: Project, operation: Name("finish") },
        PlanAction { owner: "test:ignored-alias", role: Test, operation: Name("finish") },
        PlanAction { owner: "project:miss", role: Project, operation: Name("unplanned-name") },
    ];
    let direct = vec!["script:direct", "project:run"];
    let names = plan_owner_names(direct, &actions, &ops);
    proof {
        reveal_strlit("prepare"); reveal_strlit("finish"); reveal_strlit("unplanned-name");
        assert forall|j: int| 0 <= j < ops.len() implies
            !policy::same_operation(actions@[4].operation, #[trigger] ops@[j]) by {
            if j == 0 {} else if j == 1 {} else { assert(j == 2); }
        }
        plan_fixture_owners(actions@, ops@);
        assert(name_members(direct@) =~= set!["script:direct".spec_bytes(), "project:run".spec_bytes()]) by {
            broadcast use policy::name_members_membership;
        }
        reveal_strlit("script:direct"); reveal_strlit("project:run"); reveal_strlit("script:pre");
        reveal_strlit("test:ignored-alias"); reveal_strlit("project:miss");
        vstd::utf8::encode_utf8_decode_utf8("script:direct"@);
        vstd::utf8::encode_utf8_decode_utf8("project:run"@);
        vstd::utf8::encode_utf8_decode_utf8("script:pre"@);
        vstd::utf8::encode_utf8_decode_utf8("test:ignored-alias"@);
        vstd::utf8::encode_utf8_decode_utf8("project:miss"@);
        let owners = name_members(names@);
        assert(owners.contains("script:direct".spec_bytes()));
        assert(owners.contains("script:pre".spec_bytes()));
        assert(owners.contains("project:run".spec_bytes()));
        assert(!owners.contains("test:ignored-alias".spec_bytes()));
        assert(!owners.contains("project:miss".spec_bytes()));
    }
}
}

// Cargo builds this same release obligation as an executable for the publishing workflow.
mod compiler_inputs {
    #[cfg(not(verus_keep_ghost))]
    use verus_builtin_macros::verus;
    #[cfg(verus_keep_ghost)]
    use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

    verus! {
    pub fn deployed_check() -> (&'static str, &'static str) {
        (include_str!("../../../check.sh"), include_str!("../../../.chrono-harness/ci/native-check.json"))
    }

    /// The two compiler invocations declare their graph sources separately.
    /// Require exactly one occurrence of the name which implements public reached rows.
    pub fn contains_report_module(names: &[&str]) -> (found: bool)
        ensures found == (exists|i:int| 0 <= i < names.len()
            && names@[i].spec_bytes() == "graph.rs".spec_bytes()
            && forall|j:int| 0 <= j < names.len() && i != j ==>
                (#[trigger] names@[j]).spec_bytes() != "graph.rs".spec_bytes()),
    {
        let mut first: Option<usize> = None;
        let mut i = 0;
        while i < names.len()
            invariant i <= names.len(), match first {
                None => forall|j:int| 0 <= j < i ==> (#[trigger] names@[j]).spec_bytes() != "graph.rs".spec_bytes(),
                Some(at) => at < i && names@[at as int].spec_bytes() == "graph.rs".spec_bytes()
                    && forall|j:int| 0 <= j < i && j != at ==> (#[trigger] names@[j]).spec_bytes() != "graph.rs".spec_bytes(),
            },
            decreases names.len() - i,
        {
            if super::policy::compare_bytes(names[i].as_bytes(),"graph.rs".as_bytes()) == 0 {
                if let Some(at) = first {
                    assert forall|j:int| 0 <= j < names.len() && names@[j].spec_bytes() == "graph.rs".spec_bytes()
                        implies exists|k:int| 0 <= k < names.len() && k != j
                            && (#[trigger] names@[k]).spec_bytes() == "graph.rs".spec_bytes() by {
                        if j == at { assert(names@[i as int].spec_bytes() == "graph.rs".spec_bytes()); }
                        else { assert(names@[at as int].spec_bytes() == "graph.rs".spec_bytes()); }
                    }
                    return false;
                }
                first = Some(i);
            }
            i += 1;
        }
        first.is_some()
    }
    }

    #[cfg(not(verus_keep_ghost))]
    #[test]
    fn both_proof_roots_require_the_public_graph_module() {
        let (launcher, data) = deployed_check();
        assert!(launcher.contains(".chrono-harness/ci/native-check.json"));
        let recipe: serde_json::Value = serde_json::from_str(data).unwrap();
        let proofs = recipe["proofs"].as_array().unwrap();
        assert_eq!(proofs.len(), 2);
        for (row, (artifact, prefix)) in proofs.iter().zip([
            ("verify.filemap-graph.rlib", "crates/judge-filemap/src/"),
            (
                "verify.filemap-graph-tests.rlib",
                "crates/judge-filemap-tests/tests/../../judge-filemap/src/",
            ),
        ]) {
            assert_eq!(
                row["artifact"],
                format!(".chrono-harness/state/filemap-proofs/{artifact}")
            );
            let names: Vec<_> = row["sources"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(|s| s.as_str().unwrap().strip_prefix(prefix))
                .collect();
            assert!(contains_report_module(&names), "{artifact}");
        }
        assert!(!contains_report_module(&[]));
        assert!(!contains_report_module(&["graph.rs", "graph.rs"]));
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod support;
#[cfg(all(test, not(verus_keep_ghost)))]
#[path = "support/classification.rs"]
mod support_classification;

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn runtime_file_reader_selects_its_consumers_and_preserves_endpoint_diagnostics() {
    use chrono_judge_filemap::graph::EdgeKind;
    let run = |variant| {
        chrono_judge_filemap::produce(
            &support::views(variant, variant),
            &[support::delta("doc.txt")],
            support_classification::reply(&["doc.txt"]),
        )
    };
    let (impact, findings) = run("file_reader");
    assert!(findings.is_empty(), "{findings:?}");
    assert_eq!(impact.tests, ["test:t"]);
    let seed = impact
        .seed_causes
        .iter()
        .find(|s| s.node == "file:doc.txt")
        .unwrap();
    let witness = impact.closure.witness(&seed.id, "test:t").unwrap();
    let edges: Vec<_> = witness
        .iter()
        .map(|e| (e.from.as_str(), e.kind, e.to.as_str()))
        .collect();
    assert_eq!(
        edges,
        [
            ("file:doc.txt", EdgeKind::RuntimeInput, "file:src.bin"),
            ("file:src.bin", EdgeKind::Compile, "project:p"),
            ("project:p", EdgeKind::TestExecution, "test:t"),
        ]
    );
    let row = &impact.records["/records/filemap/files/doc.txt"];
    for record in [&row.base, &row.candidate] {
        assert_eq!(
            record.as_ref().unwrap().path,
            ".chrono-harness/filemap.project.json"
        );
    }

    for (variant, code, target) in [
        ("missing_file_reader", "E_DANGLING_EDGE", "file:missing"),
        ("invalid_file_reader_kind", "E_EDGE_TYPE", "file:src.bin"),
    ] {
        let (_, findings) = run(variant);
        assert_eq!(findings.len(), 2, "{findings:?}");
        for (finding, endpoint) in findings.iter().zip(["base", "candidate"]) {
            assert_eq!(finding.code, code);
            assert!(finding.message.contains(endpoint), "{}", finding.message);
            assert_eq!(finding.delta_refs, ["doc.txt"]);
            assert!(finding.causes.iter().any(|cause| cause == target));
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn unit_membership_changes_reach_only_the_changed_plan_while_report_changes_reach_all() {
    for (before, after, expected) in [
        ("unassigned_t2", "added_unit_member", vec!["test:t2"]),
        ("added_unit_member", "unassigned_t2", vec!["test:t2"]),
        ("assigned_units", "added_unit_member", vec!["test:t2"]),
        (
            "added_unit_member",
            "changed_unit_report",
            vec!["test:t", "test:t2"],
        ),
    ] {
        let (impact, findings) = chrono_judge_filemap::produce(
            &support::views(before, after),
            &[],
            support_classification::reply(&[]),
        );
        assert!(findings.is_empty(), "{findings:?}");
        assert_eq!(impact.tests, expected, "{before} -> {after}");
        assert_eq!(
            impact.closure.reached.contains_key("project:p"),
            expected.contains(&"test:t"),
            "{before} -> {after}"
        );
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn shared_operation_changes_follow_only_declared_units_at_both_endpoints() {
    use serde_json::json;
    let id = "/records/config/shared_operations/build~1shared";
    for (before, after, old, new, expected) in [
        (
            json!([]),
            json!(["one", "one", "missing", null]),
            vec![],
            vec!["project:p", "project:t"],
            vec!["test:t"],
        ),
        (
            json!(["two"]),
            json!([]),
            vec!["project:p2", "project:t2"],
            vec![],
            vec!["test:t2"],
        ),
        (
            json!(["one"]),
            json!(["two"]),
            vec!["project:p", "project:t"],
            vec!["project:p2", "project:t2"],
            vec!["test:t", "test:t2"],
        ),
        (
            json!([]),
            json!(["two", "one"]),
            vec![],
            vec!["project:p", "project:p2", "project:t", "project:t2"],
            vec!["test:t", "test:t2"],
        ),
    ] {
        let mut views = support::views("assigned_units", "assigned_units");
        views.base.config["execution_units"]["shared_operations"]["build/shared"] = before;
        views.candidate.config["execution_units"]["shared_operations"]["build/shared"] = after;
        let (impact, findings) =
            chrono_judge_filemap::produce(&views, &[], support_classification::reply(&[]));
        assert!(findings.is_empty(), "{findings:?}");
        let pair = &impact.records[id];
        for (row, targets) in [(&pair.base, old), (&pair.candidate, new)] {
            assert_eq!(
                row.as_ref()
                    .unwrap()
                    .targets
                    .iter()
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
                targets
            );
        }
        assert_eq!(impact.tests, expected);
        assert_eq!(impact.changes.len(), 1);
        assert_eq!(impact.changes[0].record, id);
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn inventory_preserves_command_order_and_direct_owners_across_five_documents() {
    use serde_json::json;
    let mut views = support::views("assigned_units", "assigned_units");
    for endpoint in [&mut views.base, &mut views.candidate] {
        endpoint.config["tools"][0]["version_argv"] = json!(["z", "a"]);
        endpoint.projects["projects"][0]["actions"]["execute"]["argv"] = json!(["z", "a"]);
        endpoint.judges["judges"][0]["argv"] = json!(["z", "a"]);
        endpoint.workflow["integration"]["bind"] = json!(["z", "a"]);
        endpoint.filemap["execution_plans"]["test:t"]["operations"] =
            json!(["prepare.p", "execute.t"]);
    }
    views.environments = Some([
        std::collections::BTreeMap::from([("PATH".into(), "bin".into())]),
        std::collections::BTreeMap::new(),
    ]);
    views.candidate.filemap["execution_plans"]["test:t"]["operations"] = json!([]);
    views.candidate.workflow["integration"]["bind"] = json!(["a", "z"]);
    let (impact, findings) =
        chrono_judge_filemap::produce(&views, &[], support_classification::reply(&[]));
    assert!(findings.is_empty(), "{findings:?}");
    let row = |id: &str| impact.records[id].candidate.as_ref().unwrap();
    for (id, file, pointer) in [
        ("/records/config/tools/sh", "config.json", "/version_argv"),
        (
            "/records/projects/projects/p",
            "projects.json",
            "/actions/execute/argv",
        ),
        (
            "/records/judges/judges/registration",
            "judges.json",
            "/argv",
        ),
    ] {
        assert_eq!(row(id).path, format!(".chrono-harness/{file}"));
        assert_eq!(row(id).value.pointer(pointer).unwrap(), &json!(["z", "a"]));
    }
    let workflow = "/records/workflow/fields/integration";
    assert_eq!(row(workflow).path, ".chrono-harness/workflow.json");
    assert_eq!(row(workflow).value["bind"], json!(["a", "z"]));
    assert!(
        !impact
            .changes
            .iter()
            .any(|change| change.record == workflow)
    );
    let env = "/records/config/environment/PATH";
    assert_eq!(
        impact.records[env].base.as_ref().unwrap().value["effective"],
        "bin"
    );
    assert_eq!(
        row(env).value,
        json!({"inherit":true,"value":null,"effective":null})
    );
    let plan = "/records/filemap/execution_plans/test:t";
    assert_eq!(row(plan).path, ".chrono-harness/FILEMAP.json");
    assert_eq!(
        impact.records[plan].base.as_ref().unwrap().value["operations"],
        json!(["prepare.p", "execute.t"])
    );
    assert_eq!(row(plan).value["operations"], json!([]));
    for id in [plan, "/records/config/unit_tests/one/test:t"] {
        let owners = |record: &chrono_judge_filemap::Record| {
            record.targets.iter().cloned().collect::<Vec<_>>()
        };
        assert_eq!(
            owners(impact.records[id].base.as_ref().unwrap()),
            ["project:p", "project:t"]
        );
        assert_eq!(owners(row(id)), ["project:t"]);
    }
    assert_eq!(impact.tests, ["test:t"]);
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn file_rows_retain_physical_origins_and_only_moves_between_files_trigger_tests() {
    let run = |base, candidate| {
        chrono_judge_filemap::produce(
            &support::views(base, candidate),
            &[],
            support_classification::reply(&[]),
        )
    };
    let id = "/records/filemap/files/src.bin";
    let (impact, findings) = run("fragment", "moved_fragment");
    assert!(findings.is_empty(), "{findings:?}");
    let pair = serde_json::to_value(&impact.records[id]).unwrap();
    assert_eq!(
        pair["base"]["path"],
        ".chrono-harness/filemap.template.json"
    );
    assert_eq!(pair["base"]["source_pointer"], "/files/4");
    assert_eq!(
        pair["candidate"]["path"],
        ".chrono-harness/filemap.project.json"
    );
    assert_eq!(pair["candidate"]["source_pointer"], "/files/0");
    assert_eq!(
        impact
            .changes
            .iter()
            .find(|c| c.record == id)
            .unwrap()
            .fields,
        ["/$registry_path"]
    );
    assert_eq!(impact.tests, ["test:t"]);

    let (impact, findings) = run("fragment", "reordered_fragment");
    assert!(findings.is_empty(), "{findings:?}");
    assert!(impact.changes.is_empty());
    assert!(impact.tests.is_empty());

    let (impact, findings) = run("standard", "fragment");
    assert!(findings.is_empty(), "{findings:?}");
    let flat = serde_json::to_value(&impact.records[id].base).unwrap();
    assert_eq!(flat["path"], support::FM);
    assert!(flat.get("source_pointer").is_none());
    assert_eq!(impact.tests, ["test:t"]);
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn fragment_findings_cite_a_changed_source_or_its_fixed_root() {
    let source = ".chrono-harness/filemap.template.json";
    for changes in [vec![], vec![support::delta(source)]] {
        let (impact, findings) = chrono_judge_filemap::produce(
            &support::views("fragment_wrong_type", "changed_fragment_row"),
            &changes,
            support_classification::reply(
                &changes
                    .iter()
                    .map(|change| change.path.as_str())
                    .collect::<Vec<_>>(),
            ),
        );
        let changed = impact
            .changes
            .iter()
            .find(|c| c.record == "/records/filemap/files/src.bin")
            .unwrap();
        assert_eq!(changed.fields, ["/cost"]);
        let references: Vec<_> = findings
            .iter()
            .filter(|f| f.code == "E_EDGE_TYPE")
            .map(|f| f.delta_refs.as_slice())
            .collect();
        if changes.is_empty() {
            assert_eq!(
                references,
                [
                    ["/registries/base/filemap"],
                    ["/registries/candidate/filemap"]
                ]
            );
        } else {
            assert_eq!(references, [[source], [source]]);
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn cost_inventory_moves_only_the_explicitly_reassigned_test() {
    use chrono_judge_filemap::produce;
    let views = support::views("measured_cost", "new_cost");
    let (impact, findings) = produce(&views, &[], support_classification::reply(&[]));
    assert!(findings.is_empty(), "{findings:?}");
    let old_model = &impact.records["/records/filemap/cost_models/unknown"];
    let new_model = &impact.records["/records/filemap/cost_models/new"];
    let before = &old_model.base.as_ref().unwrap().targets;
    let after = &old_model.candidate.as_ref().unwrap().targets;
    assert_eq!(before.len(), 13);
    assert!(before.contains("file:src.bin"));
    assert!(before.contains("test:t"));
    assert_eq!(
        before
            .difference(after)
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["test:t"]
    );
    assert!(after.is_subset(before));
    assert!(new_model.base.is_none());
    assert_eq!(
        new_model
            .candidate
            .as_ref()
            .unwrap()
            .targets
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["test:t"]
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn owner_inventory_moves_only_the_explicitly_reassigned_file() {
    let (impact, findings) = produce(
        &views("standard", "retarget"),
        &[],
        support_classification::reply(&[]),
    );
    assert!(findings.is_empty(), "{findings:?}");
    use chrono_judge_filemap::produce;
    use support::views;
    let host = &impact.records["/records/projects/owners/host"];
    let project = &impact.records["/records/projects/owners/p"];
    let before = &host.base.as_ref().unwrap().targets;
    let after = &host.candidate.as_ref().unwrap().targets;
    assert_eq!(before.len(), 12);
    assert_eq!(
        before
            .difference(after)
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["file:src.bin"]
    );
    assert!(after.is_subset(before));
    assert!(project.base.as_ref().unwrap().targets.is_empty());
    assert_eq!(
        project
            .candidate
            .as_ref()
            .unwrap()
            .targets
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["file:src.bin"]
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn plan_record_changes_seed_direct_and_predecessor_owners_at_either_endpoint() {
    use chrono_judge_filemap::produce;
    use serde_json::json;
    use std::collections::BTreeSet;
    use support::views;
    let record = "/records/filemap/execution_plans/test:t";
    let direct = BTreeSet::from(["project:t".to_owned()]);
    let both = BTreeSet::from(["project:p".to_owned(), "project:t".to_owned()]);
    for adding in [true, false] {
        let mut registered = views("plan", "plan");
        let changed = if adding {
            &mut registered.candidate
        } else {
            &mut registered.base
        };
        changed.filemap["execution_plans"]["test:t"]["operations"] =
            json!(["unused", "execute.p", "execute.p", "execute.t"]);
        let (impact, findings) = produce(&registered, &[], support_classification::reply(&[]));
        assert!(findings.is_empty(), "{findings:?}");
        let pair = &impact.records[record];
        assert_eq!(
            &pair.base.as_ref().unwrap().targets,
            if adding { &direct } else { &both }
        );
        assert_eq!(
            &pair.candidate.as_ref().unwrap().targets,
            if adding { &both } else { &direct }
        );
        let seeded: BTreeSet<_> = impact
            .seed_causes
            .iter()
            .filter(|s| s.reference == record && s.reason == "record-change")
            .map(|s| s.node.clone())
            .collect();
        assert_eq!(seeded, both);
        assert_eq!(impact.tests, ["test:t"]);
    }
    let mut registered = views("plan", "plan");
    let action = &mut registered
        .candidate
        .nodes
        .get_mut("project:p")
        .unwrap()
        .definitions[0];
    action.value["actions"]["execute"]["operation"] = json!({"op":1});
    registered.candidate.filemap["execution_plans"]["test:t"]["operations"] =
        json!([{"op":2}, {"op":1}, {"op":2}]);
    let key = "a~/\u{03bb}";
    registered.base.filemap[key] = json!({"x/y":{"~":false},"unchanged":1});
    registered.candidate.filemap[key] = json!({"x/y":{"~":true},"unchanged":1});
    let (impact, _) = produce(&registered, &[], support_classification::reply(&[]));
    assert_eq!(
        impact.records[record].candidate.as_ref().unwrap().targets,
        both
    );
    assert_eq!(impact.tests, ["test:t"]);
    let change = impact
        .changes
        .iter()
        .find(|row| row.record == "/records/filemap/fields/a~0~1\u{03bb}")
        .unwrap();
    assert_eq!(change.fields, ["/x~1y/~0"]);
    registered.candidate.filemap["execution_plans"]["test:t"]["operations"] =
        json!([{"op":2}, {"op":2}]);
    let (unrelated, _) = produce(&registered, &[], support_classification::reply(&[]));
    assert_eq!(
        unrelated.records[record]
            .candidate
            .as_ref()
            .unwrap()
            .targets,
        direct
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn impact_views_reject_incomplete_or_over_budget_streams() {
    use chrono_judge_filemap::registration::decode_view;
    use std::io::Write;
    let plain = vec![b'a'; 4096];
    let mut encoder = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
    encoder.write_all(&plain).unwrap();
    let gzip = encoder.finish().unwrap();
    assert_eq!(decode_view(plain.clone(), 4096).unwrap(), plain);
    assert_eq!(decode_view(gzip.clone(), 4096).unwrap(), plain);
    assert!(decode_view(plain, 4095).is_err());
    assert!(decode_view(gzip.clone(), 4095).is_err());
    assert!(decode_view(gzip[..gzip.len() - 1].to_vec(), 4096).is_err());
    assert!(decode_view(gzip.repeat(2), 8192).is_err());
    let mut corrupt = gzip;
    *corrupt.last_mut().unwrap() ^= 1;
    assert!(decode_view(corrupt, 4096).is_err());
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn scoped_closure_preserves_all_shared_causes_and_costs() {
    use chrono_judge_filemap::{decode_impact, impact_summary, scope_impact, wire_impact};
    use policy::{EdgeKind, Origin, UnionEdge, closure_for_bound_roots};
    use serde_json::json;
    let (mut impact, _) = chrono_judge_filemap::produce(
        &support::views("standard", "standard"),
        &[support::delta("src.bin")],
        support_classification::reply(&["src.bin"]),
    );
    let mut small = impact.clone();
    scope_impact(&mut small).unwrap();
    assert_eq!(wire_impact(small.clone()).unwrap(), json!(small));
    let root = "project:shared";
    for i in 0..128 {
        let id = format!("source/{i:04}/{}", "ab".repeat(64));
        impact.seed_causes.push(seed(&id, root, "source", "change"));
    }
    for i in 0..256 {
        impact.edges.push(UnionEdge {
            edge: edge(root, EdgeKind::Compile, &format!("project:client-{i:03}")),
            origin: Origin::Both,
        });
    }
    impact.closure = closure_for_bound_roots(&impact.edges, &impact.seed_causes);
    let before = serde_json::to_value(&impact).unwrap();
    assert_eq!(wire_impact(impact.clone()).unwrap(), before);
    scope_impact(&mut impact).unwrap();
    let original = serde_json::to_value(&impact).unwrap();
    let plain = serde_json::to_vec(&original).unwrap();
    assert!(serde_json::to_vec(&impact.closure).unwrap().len() > 8 * 1024 * 1024);
    let packed = wire_impact(impact.clone()).unwrap();
    let bytes = serde_json::to_vec(&packed).unwrap();
    assert!(
        bytes.len() < 1024 * 1024,
        "plain {}, wire {}",
        plain.len(),
        bytes.len()
    );
    assert_eq!(wire_impact(impact).unwrap(), packed);
    let restored = decode_impact(packed.clone()).unwrap();
    assert_eq!(serde_json::to_value(restored).unwrap(), original);
    assert_eq!(
        impact_summary(&bytes[..]).unwrap(),
        impact_summary(&plain[..]).unwrap()
    );
    check_packed_cost(&packed, &plain, "/closure_v1/sha256");
    let reject = |value: serde_json::Value| {
        impact_summary(serde_json::to_vec(&value).unwrap().as_slice())
            .unwrap_err()
            .to_string()
    };
    for field in ["closure", "full_inventory_v1", "inventory_sha256"] {
        let mut mixed = packed.clone();
        mixed[field] = json!(null);
        assert_eq!(reject(mixed), "mixed or unscoped closure");
    }
    let mut unscoped = packed.clone();
    unscoped.as_object_mut().unwrap().remove("inventory_sha256");
    assert_eq!(reject(unscoped), "mixed or unscoped closure");
    let hex = packed["closure_v1"]["gzip_hex"].as_str().unwrap();
    for invalid in [
        format!("{hex}00"),
        format!("{hex}{hex}"),
        hex[..hex.len() - 2].into(),
        format!("ff{}", &hex[2..]),
    ] {
        let mut bad = packed.clone();
        bad["closure_v1"]["gzip_hex"] = json!(invalid);
        assert!(decode_impact(bad).is_err());
    }
    // Even an internally matching digest cannot authorize noncanonical JSON.
    use flate2::{Compression, write::GzEncoder};
    use sha2::{Digest, Sha256};
    use std::io::Write;
    let mut raw = serde_json::to_vec(&json!(small.closure)).unwrap();
    raw.push(b' ');
    let mut encoder = GzEncoder::new(Vec::new(), Compression::fast());
    encoder.write_all(&raw).unwrap();
    let hex_bytes = |data: &[u8]| data.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let mut wrong = packed;
    wrong["closure_v1"] = json!({
        "gzip_hex":hex_bytes(&encoder.finish().unwrap()),
        "sha256":hex_bytes(&Sha256::digest(&raw)),
    });
    assert_eq!(reject(wrong), "noncanonical closure");
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn unscoped_wire_restores_all_nodes_including_changed_and_unreached_files() {
    use chrono_judge_filemap::{
        NodeDefinition, NodePair, Record, RecordPair, decode_impact, wire_impact,
    };
    use serde_json::json;
    let (mut impact, _) = chrono_judge_filemap::produce(
        &support::views("standard", "standard"),
        &[support::delta("src.bin")],
        support_classification::reply(&["src.bin"]),
    );
    let owner = impact
        .records
        .get_mut("/records/projects/owners/host")
        .unwrap();
    for i in 0..4096 {
        let path = format!("src/~{i}.rs");
        let name = format!("file:{path}");
        let value = json!({"path":path,"kind":"source"});
        owner.base.as_mut().unwrap().targets.insert(name.clone());
        let def = NodeDefinition {
            identity: name.clone(),
            value: value.clone(),
        };
        impact.nodes.insert(
            name.clone(),
            NodePair {
                base_definitions: vec![def.clone()],
                candidate_definitions: if i == 0 { vec![] } else { vec![def] },
            },
        );
    }
    for i in 0..4096 {
        let path = format!("src/~{i}.rs");
        let name = format!("file:{path}");
        let row = Record {
            path: "map".into(),
            source_pointer: Some("/files/0".into()),
            targets: [name].into_iter().collect(),
            value: json!({"path":path,"kind":"source"}),
        };
        impact.records.insert(
            format!("/records/filemap/files/src~1~0{i}.rs"),
            RecordPair {
                base: Some(row.clone()),
                candidate: if i == 1 { None } else { Some(row) },
            },
        );
    }
    let original = serde_json::to_vec(&impact).unwrap();
    let packed = wire_impact(impact).unwrap();
    assert!(packed.get("inventory_sha256").is_none());
    assert!(packed["full_inventory_v1"]["gzip_hex"].is_string());
    check_packed_cost(&packed, &original, "/full_inventory_v1/sha256");
    assert!(serde_json::to_vec(&packed).unwrap().len() < original.len() / 5);
    let restored = decode_impact(packed.clone()).unwrap();
    assert_eq!(serde_json::to_vec(&restored).unwrap(), original);
    let summary = |v: &serde_json::Value| {
        chrono_judge_filemap::impact_summary(serde_json::to_vec(v).unwrap().as_slice())
    };
    assert_eq!(
        summary(&packed).unwrap(),
        chrono_judge_filemap::impact_summary(original.as_slice()).unwrap()
    );
    let mut mixed = packed.clone();
    mixed["full_inventory_v1"] = json!(null);
    mixed["records"] = json!(null);
    assert_eq!(
        summary(&mixed).unwrap_err().to_string(),
        "mixed full and inline inventory"
    );
    // These payloads also carry a bad digest. The first reconstruction error wins.
    for (data, reason) in [
        (
            r#"{"files":{},"nodes":{},"rows":{}}"#,
            "noncanonical full inventory",
        ),
        (
            r#"{"rows":{},"nodes":{},"files":{"src":[{"path":"map","targets":[],"value":{}},[0,0]]}}"#,
            "invalid inventory slots",
        ),
        (
            r#"{"rows":{},"nodes":{},"files":{"src":[{"path":"map","targets":[],"value":{}},[0]]}}"#,
            "missing target slot",
        ),
        (
            r#"{"rows":{},"nodes":{},"files":{"src":[{"path":"map","targets":[],"value":{"path":null}},[]]}}"#,
            "conflicting file inventory",
        ),
        (
            r#"{"rows":{"r":{"base":{"path":"map","targets":["file:src"],"value":{}},"candidate":null}},"nodes":{},"files":{"src":[{"path":"map","targets":[],"value":{}},[0]]}}"#,
            "duplicate inventory target",
        ),
        (
            r#"{"rows":{},"nodes":{},"files":{"src":[{"path":"map","targets":[],"value":{}},[]]}}"#,
            "full inventory digest mismatch",
        ),
    ] {
        use flate2::{Compression, write::GzEncoder};
        use std::io::Write;
        let mut encoder = GzEncoder::new(Vec::new(), Compression::fast());
        encoder.write_all(data.as_bytes()).unwrap();
        let encoded: String = encoder
            .finish()
            .unwrap()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let mut bad = packed.clone();
        bad["full_inventory_v1"] = json!({"gzip_hex":encoded,"sha256":"bad"});
        assert_eq!(summary(&bad).unwrap_err().to_string(), reason, "{data}");
    }
    for field in ["records", "nodes", "inventory_sha256"] {
        let mut bad = packed.clone();
        bad[field] = json!({});
        assert!(
            decode_impact(bad)
                .unwrap_err()
                .to_string()
                .contains("mixed full")
        );
    }
    let mut bad = packed.clone();
    bad["full_inventory_v1"]["sha256"] = json!("bad");
    assert!(
        decode_impact(bad)
            .unwrap_err()
            .to_string()
            .contains("digest mismatch")
    );
    let hex = packed["full_inventory_v1"]["gzip_hex"].as_str().unwrap();
    for invalid in [
        format!("{hex}00"),
        hex[..hex.len() - 2].into(),
        format!("{hex}{hex}"),
    ] {
        let mut bad = packed.clone();
        bad["full_inventory_v1"]["gzip_hex"] = json!(invalid);
        assert!(decode_impact(bad).is_err());
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn indexed_targets_round_trip_every_endpoint_and_reject_invalid_evidence() {
    use chrono_judge_filemap::Impact;
    use chrono_judge_filemap::{Record, RecordPair, impact_summary, wire_impact};
    use flate2::{Compression, write::GzEncoder};
    use serde_json::json;
    use std::io::Write;
    let (mut impact, _) = chrono_judge_filemap::produce(
        &support::views("standard", "standard"),
        &[support::delta("src.bin")],
        support_classification::reply(&["src.bin"]),
    );
    let plain = serde_json::to_value(&impact).unwrap();
    assert_eq!(wire_impact(impact.clone()).unwrap(), plain);
    let record = Record {
        path: "records".into(),
        source_pointer: Some("/rows".into()),
        targets: (0..18000)
            .map(|n| format!("file:projects/shared/target-{n:06}"))
            .collect(),
        value: json!({"origin":"host"}),
    };
    let mut changed = record.clone();
    changed.targets.insert("file:\"a\nb".into());
    impact.records.insert(
        "one".into(),
        RecordPair {
            base: Some(record.clone()),
            candidate: Some(changed.clone()),
        },
    );
    impact.records.insert(
        "two".into(),
        RecordPair {
            base: None,
            candidate: Some(record),
        },
    );
    impact.records.insert(
        "three".into(),
        RecordPair {
            base: Some(changed),
            candidate: None,
        },
    );
    let unscoped = serde_json::to_value(&impact).unwrap();
    assert_eq!(wire_impact(impact.clone()).unwrap(), unscoped);
    impact.inventory_sha256 = Some("a".repeat(64));
    let original = serde_json::to_vec(&serde_json::to_value(&impact).unwrap()).unwrap();
    let packed = wire_impact(impact.clone()).unwrap();
    assert_eq!(wire_impact(impact).unwrap(), packed);
    let bytes = serde_json::to_vec(&packed).unwrap();
    assert!(bytes.len() < original.len() / 5);
    let decoded: Impact = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        serde_json::to_vec(&serde_json::to_value(decoded).unwrap()).unwrap(),
        original
    );
    assert_eq!(
        impact_summary(&bytes[..]).unwrap(),
        impact_summary(&original[..]).unwrap()
    );
    let reject = |value: serde_json::Value| {
        impact_summary(serde_json::to_vec(&value).unwrap().as_slice())
            .unwrap_err()
            .to_string()
    };
    let mut damaged = packed.clone();
    check_packed_cost(&packed, &original, "/records/records_sha256");
    damaged["records"]["records_sha256"] = json!("different");
    assert!(reject(damaged).contains("digest mismatch"));
    let mut damaged = packed.clone();
    damaged["records"]["rows"]["one"]["base"]["targets"] = json!(["inline"]);
    assert!(reject(damaged).contains("mixed inline"));
    let hex = packed["records"]["target_index_v1"].as_str().unwrap();
    for invalid in [
        format!("{hex}00"),
        hex[..hex.len() - 2].into(),
        format!("{hex}{hex}"),
        "zz".into(),
    ] {
        let mut damaged = packed.clone();
        damaged["records"]["target_index_v1"] = json!(invalid);
        reject(damaged);
    }
    let mut oversized = GzEncoder::new(Vec::new(), Compression::fast());
    for _ in 0..=1024 {
        oversized.write_all(&[0; 65536]).unwrap();
    }
    let mut damaged = packed.clone();
    let payload: String = oversized
        .finish()
        .unwrap()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    damaged["records"]["target_index_v1"] = json!(payload);
    assert!(reject(damaged).contains("oversized target index"));
    for (body, diagnostic) in [
        (r#"{"a":[0,0]}"#, "invalid target slots"),
        (r#"{"a":[1,0]}"#, "invalid target slots"),
        (r#"{"a":[999999]}"#, "missing target slot"),
        (r#"{"a":[]}"#, "invalid target slots"),
        (r#"{"a":[0],"a":[1]}"#, "noncanonical"),
    ] {
        let mut gzip = GzEncoder::new(Vec::new(), Compression::fast());
        gzip.write_all(body.as_bytes()).unwrap();
        let payload: String = gzip
            .finish()
            .unwrap()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let mut damaged = packed.clone();
        damaged["records"]["target_index_v1"] = json!(payload);
        assert!(reject(damaged).contains(diagnostic));
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn impact_evidence_is_bound_before_evaluation_scheduling_and_collection() {
    use chrono_judge_filemap::{collection_tests, decision, endpoint_tests};
    use serde_json::{Value, json};
    use std::fs;
    use support::{CONFIG, commit, fixture_bin, git, init_endpoints, observed_delta};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let bin = fixture_bin();
    // The previous Cargo test binary may have set up these same links.
    for (name, executable) in [
        (
            "chrono-harness",
            env!("CARGO_BIN_EXE_chrono-test-filemap-runner"),
        ),
        (
            "chrono-judge-registration",
            env!("CARGO_BIN_EXE_chrono-test-registration"),
        ),
        (
            "chrono-judge-mixed",
            env!("CARGO_BIN_EXE_chrono-test-mixed"),
        ),
    ] {
        let path = bin.join(name);
        if let Ok(target) = path.read_link() {
            assert_eq!(target, std::path::Path::new(executable));
            fs::remove_file(path).unwrap();
        }
    }
    init_endpoints(&root);
    fs::write(root.join("src.bin"), br#"{"revision":"before"}"#).unwrap();
    let base = commit(&root);
    fs::write(root.join("src.bin"), br#"{"revision":"after"}"#).unwrap();
    let candidate = commit(&root);
    let delta = observed_delta(&root, &base, &candidate).unwrap();
    let endpoint = |commit: &str| json!({"root":root,"commit":commit,"tree":git(&root,&["rev-parse",&format!("{commit}^{{tree}}")])});
    let request = json!({"request_id":"filemap-evidence","config_path":CONFIG,
        "base":endpoint(&base),"candidate":endpoint(&candidate),"delta":delta,
        "observations":{},"scope":{"kind":"collect"}});
    let bytes = |value: Value| serde_json::to_vec(&value).unwrap();
    let evaluate = |req: &Value| decision(bytes(json!({"request":req})).as_slice()).unwrap();
    let collect = |req: &Value| {
        collection_tests(
            &root,
            bytes(json!({"request":req,"migration":null})).as_slice(),
        )
    };
    let schedule = |scheduling: bool| {
        endpoint_tests(
            &root,
            bytes(json!({"config":CONFIG,"base":base,"candidate":candidate,
            "scheduling":scheduling}))
            .as_slice(),
        )
    };
    let assert_error = |result: &Value, code: &str, message: &str| {
        assert_eq!(result["status"], "error", "{result}");
        assert_eq!(result["findings"].as_array().unwrap().len(), 1, "{result}");
        assert_eq!(result["findings"][0]["code"], code, "{result}");
        assert!(
            result["findings"][0]["message"]
                .as_str()
                .unwrap()
                .contains(message),
            "{result}"
        );
        assert!(result["outputs"].get("impact").is_none(), "{result}");
    };

    let evaluated = evaluate(&request);
    assert_eq!(evaluated["status"], "pass", "{evaluated}");
    assert_eq!(
        evaluated["outputs"]["registration_view"],
        json!({"registration":"fixture"})
    );
    let plain = schedule(false).unwrap();
    assert!(plain.get("witnesses").is_none());
    let explain = |commit: &str| {
        let query = json!({"config":CONFIG,"base":base,"candidate":commit,"witnesses":true});
        endpoint_tests(&root, bytes(query).as_slice()).unwrap()
    };
    let mut explained = explain(&candidate);
    let evidence = explained
        .as_object_mut()
        .unwrap()
        .remove("witnesses")
        .unwrap();
    assert_eq!(plain, explained);
    assert_eq!(evidence["base"], base);
    assert_eq!(evidence["candidate"], candidate);
    let impact: chrono_judge_filemap::Impact =
        serde_json::from_value(evidence["impact"].clone()).unwrap();
    assert_eq!(impact.tests, ["test:t"]);
    assert!(impact.retired_tests.is_empty());
    assert_eq!(
        evidence["impact"]["closure"],
        evaluated["outputs"]["impact"]["closure"]
    );
    let seed = impact
        .seed_causes
        .iter()
        .find(|s| s.node == "file:src.bin")
        .unwrap();
    let path = impact.closure.witness(&seed.id, "test:t").unwrap();
    assert_eq!(
        path.iter()
            .map(|e| (e.from.as_str(), e.to.as_str()))
            .collect::<Vec<_>>(),
        [("file:src.bin", "project:p"), ("project:p", "test:t")]
    );
    fs::write(root.join("unregistered.txt"), b"unmapped").unwrap();
    let rejected = commit(&root);
    let rejected_plain = endpoint_tests(
        &root,
        bytes(json!({"config":CONFIG,"base":base,"candidate":rejected})).as_slice(),
    )
    .unwrap();
    assert_eq!(explain(&rejected)["findings"], rejected_plain["findings"]);
    assert!(
        rejected_plain["findings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["level"] == "error")
    );

    let endpoint = support::standard();
    let native_reply = json!({
        "request_id": "linux-filemap",
        "commits": [base, candidate],
        "impact_views": {
            "base": endpoint, "candidate": endpoint, "repaired": [],
            "environments": [{}, {}],
        },
    });
    let native = |req: &Value, projection: &Value| {
        chrono_judge_filemap::native_impact(
            &root,
            bytes(json!({"request":req,"native_request_id":"linux-filemap",
                "registration":projection}))
            .as_slice(),
        )
    };
    assert_eq!(
        native(&request, &native_reply).unwrap()["impact"],
        evaluated["outputs"]["impact"]
    );
    let mut bad_reply = native_reply.clone();
    bad_reply["request_id"] = json!("other");
    assert!(
        native(&request, &bad_reply)
            .unwrap_err()
            .contains("request identity")
    );
    let mut bad_reply = native_reply.clone();
    bad_reply["commits"][0] = json!(candidate);
    assert!(
        native(&request, &bad_reply)
            .unwrap_err()
            .contains("commit pair")
    );
    let mut bad_reply = native_reply.clone();
    bad_reply["impact_views"]
        .as_object_mut()
        .unwrap()
        .remove("environments");
    assert!(
        native(&request, &bad_reply)
            .unwrap_err()
            .contains("environments")
    );
    let mut bad_delta = request.clone();
    bad_delta["delta"] = json!([]);
    assert_eq!(
        native(&bad_delta, &native_reply).unwrap_err(),
        "DELTA differs from fixed endpoints"
    );
    let scheduled = schedule(true).unwrap();
    let collected = collect(&request).unwrap();
    for result in [&plain, &scheduled, &collected] {
        assert_eq!(result["tests"], json!(["test:t"]), "{result}");
        assert_eq!(
            result["tests"], evaluated["outputs"]["impact"]["tests"],
            "{result}"
        );
        assert_eq!(result["retired_tests"], json!([]), "{result}");
        assert_eq!(result["findings"], json!([]), "{result}");
    }
    for key in ["reached", "changed_paths", "git_facts"] {
        assert!(plain.get(key).is_none(), "{plain}");
        assert!(scheduled.get(key).is_some(), "{scheduled}");
    }
    assert_eq!(scheduled["changed_paths"], json!(["src.bin"]));
    assert_eq!(scheduled["reached"], collected["reached"]);
    assert!(collected.get("changed_paths").is_none(), "{collected}");
    assert!(collected.get("git_facts").is_some(), "{collected}");

    for end in ["base", "candidate"] {
        let mut wrong = request.clone();
        wrong[end]["tree"] = json!("0".repeat(40));
        assert_error(&evaluate(&wrong), "E_INPUT", "fixed endpoint tree mismatch");
        assert_eq!(collect(&wrong).unwrap_err(), "fixed endpoint tree mismatch");
    }
    let mut wrong = request.clone();
    wrong["delta"][0]["new_mode"] = json!("100755");
    assert_error(
        &evaluate(&wrong),
        "E_INPUT",
        "DELTA differs from fixed endpoints",
    );
    assert_eq!(
        collect(&wrong).unwrap_err(),
        "DELTA differs from fixed endpoints"
    );
    for (field, bad) in [
        (
            "candidate",
            json!({"root":"/other","commit":candidate,"tree":request["candidate"]["tree"]}),
        ),
        ("scope", json!({"kind":"execute"})),
        ("scope", Value::Null),
    ] {
        let mut wrong = request.clone();
        wrong[field] = bad;
        assert_eq!(
            collect(&wrong).unwrap_err(),
            "FILEMAP collection requires this checkout and a collection scope"
        );
        assert_eq!(
            native(&wrong, &native_reply).unwrap_err(),
            "FILEMAP native impact requires this checkout and a collection scope"
        );
    }

    let reply = root.join("registration-reply");
    let reader = root.join(".git/reader-faults");
    let large = root.join(".git/large-originals");
    let scenario = root.join(".git/bulk-case");
    let handoffs = root.join(".git/bulk.log");
    for (mode, case, big) in [
        ("endpoints", "exact", false),
        ("endpoints", "bulk", false),
        ("endpoints", "missing", false),
        ("endpoints", "short", false),
        ("endpoints", "replaced", false),
        ("endpoints", "failed", false),
        ("endpoints", "bulk", true),
        ("request", "bulk", true),
        ("collection", "small", true),
    ] {
        if big {
            fs::write(&large, []).unwrap();
        }
        fs::write(&scenario, case).unwrap();
        fs::write(&handoffs, []).unwrap();
        let started = std::time::Instant::now();
        match (mode, case) {
            ("request", _) => assert_eq!(evaluate(&request), evaluated),
            ("collection", _) => assert_eq!(collect(&request).unwrap(), collected),
            (_, "missing" | "short" | "replaced") => {
                assert!(schedule(true).unwrap_err().contains("receipt"))
            }
            (_, "failed") => {
                assert_eq!(schedule(true).unwrap_err(), "command failed after writing")
            }
            _ => assert_eq!(schedule(true).unwrap(), scheduled),
        }
        let elapsed = started.elapsed();
        // A second dispatch would append another JSON document.
        let mut result: Value = serde_json::from_slice(&fs::read(&handoffs).unwrap()).unwrap();
        let directory = result.as_object_mut().unwrap().remove("directory").unwrap();
        assert!(!std::path::Path::new(directory.as_str().unwrap()).exists());
        assert_eq!(result["mode"], mode);
        let request = result["request"].as_u64().unwrap();
        let response = result["response"].as_u64().unwrap();
        assert_eq!(request > 67_108_864, big);
        if case == "exact" {
            assert_eq!(response, 8_388_608);
        }
        let file = !matches!(case, "small" | "exact");
        if file {
            assert_eq!(response, 8_388_609);
        }
        assert_eq!(result["stdin"], if big { 80 } else { request });
        assert_eq!(result["stdout"], if file { 80 } else { response });
        assert_eq!(
            result["files"],
            u64::from(big) * request + u64::from(file) * response
        );
        eprintln!("impact-views-v1 {case} {elapsed:?} {result}");
    }
    fs::remove_file(&scenario).unwrap();
    fs::remove_file(&large).unwrap();
    let log = root.join(".git/reader-log");
    let recorded = || {
        fs::read_to_string(&log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .collect::<Vec<_>>()
    };
    let run_wire = |operation: &str, input: &[u8], exchange: Option<&chrono_bulk::Exchange>| {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let executable = std::path::Path::new(env!("CARGO_BIN_EXE_chrono-test-filemap-runner"))
            .with_file_name("chrono-judge-filemap");
        let mut env = std::collections::BTreeMap::new();
        if let Some(link) = exchange {
            link.configure(&mut env);
        }
        let mut child = Command::new(executable)
            .current_dir(&root)
            .arg(operation)
            .envs(env)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        child.wait_with_output().unwrap()
    };
    let run_cli = |operation: &str, input: Value| {
        run_wire(operation, &serde_json::to_vec(&input).unwrap(), None)
    };
    let plan = root.join(".git/mixed-plan");
    let capture = root.join(".git/mixed-classify");
    let closed = root.join(".git/reader-closed");
    let document_query = json!({"base":["src.bin"],"candidate":["src.bin"]});
    let mut projection = native_reply.clone();
    let views = &mut projection["impact_views"];
    // A candidate declaration makes the old blob eligible too. The second
    // surface row must not replace the first row on either side.
    let fields = json!([{"path":"src.bin","pointers":["/revision"]}]);
    views["candidate"]["config"]["semantic_fields"] = fields.clone();
    for side in ["base", "candidate"] {
        let files = views[side]["filemap"]["files"].as_array_mut().unwrap();
        let mut duplicate = files
            .iter()
            .find(|r| r["path"] == "src.bin")
            .unwrap()
            .clone();
        duplicate["surface"] = json!("rule");
        files.push(duplicate);
    }
    let blobs = || {
        recorded()
            .into_iter()
            .filter(|q| q["op"] == "json-blob")
            .collect::<Vec<_>>()
    };
    let blob = |side| json!({"op":"json-blob","endpoint":side,"path":"src.bin"});
    let read_json =
        |path: &std::path::Path| serde_json::from_slice::<Value>(&fs::read(path).unwrap()).unwrap();
    fs::write(&reader, "record").unwrap();
    fs::write(&plan, bytes(document_query.clone())).unwrap();
    let projected = native(&request, &projection).unwrap();
    assert_eq!(projected["impact"]["tests"], json!(["test:t"]));
    assert_eq!(blobs(), [blob("base"), blob("candidate")]);
    assert_eq!(
        read_json(&root.join(".git/mixed-input")),
        json!({"base":[],"candidate":fields,"delta":delta})
    );
    let actual = read_json(&capture);
    assert_eq!(actual["before"], json!({"src.bin":{"revision":"before"}}));
    assert_eq!(actual["after"], json!({"src.bin":{"revision":"after"}}));
    for side in ["base", "candidate"] {
        assert_eq!(actual[side]["surfaces"], json!({"src.bin":"product"}));
    }
    assert_eq!(actual["delta"], json!(delta));
    assert_eq!(fs::read(&closed).unwrap(), b"eof");

    // Use the registered candidate config instead of the Git blob at that path.
    let mut registered = projection.clone();
    registered["impact_views"]["candidate"]["effective_config_path"] = json!("src.bin");
    fs::write(&log, "").unwrap();
    native(&request, &registered).unwrap();
    assert_eq!(blobs(), [blob("base")]);
    assert_eq!(
        read_json(&capture)["after"]["src.bin"],
        registered["impact_views"]["candidate"]["config"]
    );

    let roles = ["config", "judges", "projects", "filemap", "workflow"];
    for (before, after) in roles.into_iter().zip(roles.into_iter().rev()) {
        let mut input = projection.clone();
        for (side, role) in [("base", before), ("candidate", after)] {
            let view = &mut input["impact_views"][side];
            // Make each successive role collide with every earlier role.
            view["effective_config_path"] = json!("src.bin");
            for name in roles.into_iter().skip(1) {
                if role == "config" {
                    break;
                }
                view["config"]["registries"][name] = json!("src.bin");
                if name == role {
                    break;
                }
            }
        }
        fs::write(&log, "").unwrap();
        fs::write(&capture, b"").unwrap();
        let cli = run_cli(
            "native-impact-v1",
            json!({
                "request":request,"native_request_id":"linux-filemap","registration":input
            }),
        );
        assert!(cli.status.success() && cli.stderr.is_empty(), "{cli:?}");
        let result: Value = serde_json::from_slice(&cli.stdout).unwrap();
        assert_eq!(result["impact"]["tests"], json!(["test:t"]));
        assert!(blobs().is_empty());
        let classified = read_json(&capture);
        assert_eq!(
            classified["before"]["src.bin"],
            input["impact_views"]["base"][before]
        );
        assert_eq!(
            classified["after"]["src.bin"],
            input["impact_views"]["candidate"][after]
        );
    }

    let reply_file = root.join(".git/mixed-reply");
    fs::write(&reply_file, br#"{"rule_paths":[],"rule_paths":[]}"#).unwrap();
    let rejected = native(&request, &projection).unwrap();
    assert_eq!(rejected["findings"][0]["code"], "E_WORKFLOW_INPUT");
    assert!(
        rejected["findings"][0]["message"]
            .as_str()
            .unwrap()
            .contains("duplicate JSON member rule_paths")
    );
    fs::remove_file(reply_file).unwrap();
    fs::remove_file(&capture).unwrap();
    for (fault, paths, reason, expected) in [
        (
            "record",
            json!({"base":["src.bin","src.bin"],"candidate":["src.bin"]}),
            "invalid document-paths-v1 reply for src.bin",
            vec![blob("base")],
        ),
        (
            "record",
            json!({"base":["doc.txt"],"candidate":["src.bin"]}),
            "invalid document-paths-v1 reply for doc.txt",
            vec![],
        ),
        (
            "record blob-error",
            document_query.clone(),
            "blob rejected at base",
            vec![blob("base")],
        ),
        (
            "record blob-error",
            json!({"base":[],"candidate":["src.bin"]}),
            "blob rejected at candidate",
            vec![blob("candidate")],
        ),
        (
            "record truncate",
            document_query.clone(),
            "E_PROTOCOL: incomplete Git facts response",
            vec![blob("base")],
        ),
    ] {
        fs::write(&reader, fault).unwrap();
        fs::write(&log, "").unwrap();
        fs::write(&plan, bytes(paths)).unwrap();
        fs::write(&closed, "").unwrap();
        assert_eq!(native(&request, &projection).unwrap_err(), reason);
        assert_eq!(blobs(), expected);
        assert!(!capture.exists());
        if !fault.contains("truncate") {
            assert_eq!(fs::read(&closed).unwrap(), b"eof");
        }
    }
    fs::write(&plan, br#"{"base":[],"base":[],"candidate":[]}"#).unwrap();
    assert!(
        native(&request, &projection)
            .unwrap_err()
            .contains("duplicate JSON member base")
    );
    fs::write(&plan, b"{").unwrap();
    assert!(native(&request, &projection).unwrap_err().contains("EOF"));
    assert!(!capture.exists());
    // Failure to read the plan is fatal. A classifier error is a finding
    // only once we have a usable environment for producing the impact.
    fs::write(&reader, "").unwrap();
    fs::write(&reply, "environment-error").unwrap();
    assert_error(&evaluate(&request), "E_INPUT", "EOF");
    assert!(collect(&request).unwrap_err().contains("EOF"));
    assert!(!capture.exists());
    fs::write(&plan, bytes(json!({"base":[],"candidate":[]}))).unwrap();
    let bad_reply = root.join(".git/mixed-reply");
    fs::write(&bad_reply, b"{").unwrap();
    assert_error(&evaluate(&request), "E_INPUT", "environment unavailable");
    assert!(capture.exists());
    assert_eq!(collect(&request).unwrap_err(), "environment unavailable");
    fs::write(&reply, "").unwrap();
    let classified = evaluate(&request);
    assert_eq!(classified["findings"][0]["code"], "E_WORKFLOW_INPUT");
    assert_eq!(classified["outputs"]["impact"]["tests"], json!(["test:t"]));
    fs::remove_file(&bad_reply).unwrap();
    fs::remove_file(plan).unwrap();
    fs::write(&log, "").unwrap();
    fs::write(&reader, "record").unwrap();
    let mut invalid = request.clone();
    invalid["base"]["tree"] = json!("0".repeat(40));
    invalid["candidate"]["tree"] = json!("1".repeat(40));
    invalid["delta"] = json!([]);
    assert_eq!(
        collect(&invalid).unwrap_err(),
        "fixed endpoint tree mismatch"
    );
    let base_check = json!({"op":"verify-tree","endpoint":"base"});
    let candidate_check = json!({"op":"verify-tree","endpoint":"candidate"});
    assert_eq!(recorded(), [base_check.clone()]);
    fs::write(&log, "").unwrap();
    invalid["base"] = request["base"].clone();
    assert_eq!(
        native(&invalid, &native_reply).unwrap_err(),
        "fixed endpoint tree mismatch"
    );
    assert_eq!(recorded(), [base_check.clone(), candidate_check.clone()]);
    fs::write(&log, "").unwrap();
    fs::write(&reader, "record snapshot").unwrap();
    assert_eq!(collect(&request).unwrap_err(), "snapshot rejected at base");
    assert_eq!(
        recorded(),
        [
            base_check,
            candidate_check,
            json!({"op":"delta"}),
            json!({"op":"registry-snapshot","endpoint":"base"})
        ]
    );

    // Keep the runner available while making Registration undiscoverable.
    let isolated = root.join(".git/runner-only");
    fs::create_dir(&isolated).unwrap();
    let runner = std::path::Path::new(env!("CARGO_BIN_EXE_chrono-test-filemap-runner"));
    std::os::unix::fs::symlink(runner, isolated.join("chrono-harness")).unwrap();
    fs::write(&reader, "bound-invalid").unwrap();
    for (scheduling, expected) in [
        (true, "invalid type: boolean"),
        (false, "executable not found: chrono-judge-registration"),
    ] {
        use std::process::{Command, Stdio};
        let mut child = Command::new(runner.with_file_name("chrono-judge-filemap"))
            .arg("endpoint-tests")
            .env("PATH", &isolated)
            .current_dir(&root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(
            child.stdin.take().unwrap(),
            &json!({"config":CONFIG,"base":base,"candidate":candidate,"scheduling":scheduling}),
        )
        .unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(expected),
            "{out:?}"
        );
    }
    fs::write(&reader, "bound-path").unwrap();
    fs::write(&reply, "bound-path").unwrap();
    let bound = schedule(true).unwrap();
    assert_eq!(bound["tests"], plain["tests"]);
    assert_eq!(
        bound["git_facts"]["environment"]["inherited"]["PATH"],
        "observed"
    );

    fs::write(&reader, "trace").unwrap();
    fs::write(&reply, "trace").unwrap();
    let merged = json!({"binding":"same","processes":["before","remote","after"]});
    let local = json!({"binding":"same","processes":["before","after"]});
    let endpoint = json!({
        "config":CONFIG,"base":base,"candidate":candidate,"scheduling":true,"witnesses":true
    });
    let query_cli = || run_cli("endpoint-tests", endpoint.clone());
    let cli = query_cli();
    assert!(cli.status.success() && cli.stderr.is_empty(), "{cli:?}");
    let input = serde_json::to_vec(&endpoint).unwrap();
    assert!(input.len() > 128 && cli.stdout.len() > 128);
    for (req, rep) in [(128, 128), (4096, 128), (128, 1 << 20), (4096, 1 << 20)] {
        let link =
            chrono_bulk::Exchange::new("endpoint-tests", &input, req, rep, 4096, 1 << 20).unwrap();
        let wire = link.input(&input);
        assert_eq!(wire == input, req == 4096);
        let out = run_wire("endpoint-tests", wire, Some(&link));
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
        assert_eq!(
            out.stdout.starts_with(chrono_bulk::RECEIPT_PREFIX),
            rep == 128
        );
        assert_eq!(link.finish(out.stdout).unwrap(), cli.stdout);
    }
    let link =
        chrono_bulk::Exchange::new("endpoint-tests", &input, 128, 128, 4096, 1 << 20).unwrap();
    let mut corrupted = link.input(&input).to_vec();
    corrupted[30] ^= 1;
    let out = run_wire("endpoint-tests", &corrupted, Some(&link));
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(out.stdout.is_empty() && String::from_utf8_lossy(&out.stderr).contains("receipt"));
    let witness: Value = serde_json::from_slice(&cli.stdout).unwrap();
    assert_eq!(witness["witnesses"]["impact"], evidence["impact"]);
    assert_eq!(witness["git_facts"], merged);
    assert_eq!(witness["changed_paths"], json!(["src.bin"]));
    let with_view = evaluate(&request);
    assert_eq!(with_view["outputs"]["git_facts"], merged);
    assert_eq!(collect(&request).unwrap()["git_facts"], merged);
    assert_eq!(schedule(true).unwrap()["git_facts"], merged);
    assert_eq!(schedule(false).unwrap(), plain);
    let migration = json!({"units":["one","two"],"originals":{
        "schema":"chrono-full-collection/v1",
        "reports":[{"unit":"one","path":"one.json","sha256":"a".repeat(64)},
                   {"unit":"two","path":"two.json","sha256":"b".repeat(64)}]
    }});
    fs::write(root.join("expected-migration"), bytes(migration.clone())).unwrap();
    fs::write(&reply, "migration").unwrap();
    let mut query = json!({"request":request,"migration":migration});
    query["request"]["scope"]["manifest"] = json!("manifest.json");
    let migrated = run_cli("collection-tests-v1", query.clone());
    assert!(
        migrated.status.success() && migrated.stderr.is_empty(),
        "{migrated:?}"
    );
    let result: Value = serde_json::from_slice(&migrated.stdout).unwrap();
    assert_eq!(result["git_facts"], merged);
    assert_eq!(result["tests"], collected["tests"]);
    assert_eq!(result["findings"], json!([]));
    let path = json!("environment:PATH");
    assert!(!collected["reached"].as_array().unwrap().contains(&path));
    assert!(result["reached"].as_array().unwrap().contains(&path));
    let rejected = |input: Value, expected: &str| {
        let out = run_cli("collection-tests-v1", input);
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(err.contains(expected), "{err}");
    };
    let mut changed = query.clone();
    changed["migration"]["originals"]["reports"][1]["sha256"] = json!("c".repeat(64));
    let missing = "missing original migration inputs for the selected units";
    rejected(changed, missing);
    query["migration"]["units"] = json!(["two", "one"]);
    rejected(query.clone(), missing);
    query["request"]["delta"] = json!([]);
    rejected(query, "DELTA differs from fixed endpoints");
    fs::write(&reply, "trace").unwrap();
    let mut shared = request.clone();
    shared["judge_id"] = json!("filemap");
    shared["prior_results"] = json!([{"judge_id":"registration",
        "outputs":{"registration_view":{"registration":"fixture"}}}]);
    let reused = evaluate(&shared);
    assert_eq!(reused["status"], "pass", "{reused}");
    assert_eq!(reused["outputs"]["impact"], evaluated["outputs"]["impact"]);
    assert!(reused["outputs"].get("registration_view").is_none());
    for (field, value) in [
        ("judge_id", Value::Null),
        ("judge_id", json!("unknown")),
        ("prior_results", json!(false)),
    ] {
        let mut incomplete = shared.clone();
        incomplete[field] = value;
        assert_eq!(evaluate(&incomplete), with_view);
    }
    shared["prior_results"][0]["outputs"]["registration_view"] = json!({});
    assert_eq!(evaluate(&shared), with_view);

    for (fault, code, message, facts) in [
        ("trace-error", "E_SEMANTIC_SOURCE", "with evidence", &merged),
        (
            "trace-conflict",
            "E_INPUT",
            "conflicting registration environment result",
            &merged,
        ),
        (
            "trace-invalid-error",
            "E_INPUT",
            "invalid registration error",
            &local,
        ),
        ("trace-foreign", "E_INPUT", "query identity", &local),
        (
            "environment-error",
            "E_INPUT",
            "environment unavailable",
            &local,
        ),
    ] {
        fs::write(&reply, fault).unwrap();
        let out = evaluate(&request);
        assert_error(&out, code, message);
        assert_eq!(&out["outputs"]["git_facts"], facts, "{out}");
        assert!(out["outputs"].get("registration_view").is_none());
    }
    for (local, fault, reason) in [
        ("trace-unbound", "trace", "unbound local reader"),
        ("trace", "trace-unbound", "unbound registration reader"),
        ("trace-absent", "trace-absent", "missing local processes"),
        ("trace", "trace-absent", "missing registration processes"),
        (
            "trace",
            "trace-mismatch",
            "registration and FILEMAP bindings differ",
        ),
        (
            "trace-invalid",
            "trace-malformed",
            "invalid local processes",
        ),
        ("trace", "trace-malformed", "invalid registration processes"),
        ("trace-short", "trace", "missing reader prefix"),
    ] {
        fs::write(&reader, local).unwrap();
        fs::write(&reply, fault).unwrap();
        let out = evaluate(&request);
        assert_error(&out, "E_INPUT", &format!("E_GIT_FACTS: {reason}"));
        assert_eq!(out["outputs"], json!({}));
    }
    fs::write(&reader, "trace").unwrap();
    fs::write(&reply, "missing-facts").unwrap();
    let cli = query_cli();
    assert_eq!(cli.status.code(), Some(2));
    assert!(cli.stdout.is_empty());
    assert_eq!(cli.stderr, b"missing registration scheduling Git facts\n");
    assert_eq!(
        schedule(true).unwrap_err(),
        "missing registration scheduling Git facts"
    );
    assert_eq!(schedule(false).unwrap(), plain);
    fs::write(&reader, "").unwrap();
    for fault in ["wrong-identity", "wrong-candidate"] {
        fs::write(&reply, fault).unwrap();
        let error = "E_PROTOCOL: registration impact query identity";
        assert_error(&evaluate(&request), "E_INPUT", error);
        assert_eq!(collect(&request).unwrap_err(), error);
        assert_eq!(schedule(true).unwrap_err(), error);
        assert_eq!(schedule(false).unwrap_err(), error);
    }
    fs::write(&reply, "wrong-request").unwrap();
    assert_error(
        &evaluate(&request),
        "E_INPUT",
        "registration impact query identity",
    );
    fs::write(&reply, "missing-view").unwrap();
    assert_error(&evaluate(&request), "E_INPUT", "missing registration view");
    assert_eq!(collect(&request).unwrap()["tests"], json!(["test:t"]));
    fs::write(&reply, "other-error").unwrap();
    assert_error(&evaluate(&request), "E_INPUT", "E_OTHER: evidence rejected");
    fs::write(&reply, "semantic-error").unwrap();
    assert_error(
        &evaluate(&request),
        "E_SEMANTIC_SOURCE",
        "E_SEMANTIC_SOURCE: evidence rejected",
    );

    fs::write(&reader, "observation close").unwrap();
    let result = evaluate(&request);
    assert_error(&result, "E_INPUT", "observation failed");
    assert!(result["outputs"].get("git_facts").is_none(), "{result}");
    fs::write(&reader, "facts close").unwrap();
    let result = evaluate(&request);
    assert_error(&result, "E_INPUT", "git-facts-v1 exited");
    assert_eq!(
        result["outputs"]["git_facts"]["processes"],
        json!([{"observations":2}])
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn version_reports_stdout_write_failure() {
    use std::process::Command;

    let manifest: toml::Value =
        toml::from_str(include_str!("../../judge-filemap/Cargo.toml")).unwrap();
    let package_version = manifest["package"]["version"].as_str().unwrap();
    let runner = std::path::Path::new(env!("CARGO_BIN_EXE_chrono-test-filemap-runner"));
    let mut command = Command::new(runner.with_file_name("chrono-judge-filemap"));
    command.arg("--version");

    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(
        output.stdout,
        format!("chrono-judge-filemap {package_version}\n").as_bytes()
    );
    assert!(output.stderr.is_empty(), "{output:?}");

    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let output = command.stdout(writer).output().unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let stderr = std::str::from_utf8(&output.stderr).unwrap();
    assert!(stderr.contains("Broken pipe"), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn cli_preserves_judge_arguments_and_streams_but_rejects_query_extras() {
    use std::{
        ffi::OsStr,
        io::Write,
        os::unix::ffi::OsStrExt,
        process::{Command, Stdio},
    };
    let fixture = CostQuery::new();
    let root = fixture.root.path();
    let runner = std::path::Path::new(env!("CARGO_BIN_EXE_chrono-test-filemap-runner"));
    let exe = runner
        .with_file_name("chrono-judge-filemap")
        .canonicalize()
        .unwrap();
    let manifest: toml::Value =
        toml::from_str(include_str!("../../judge-filemap/Cargo.toml")).unwrap();
    let command = || {
        let mut cmd = Command::new(&exe);
        cmd.current_dir(root)
            .env("PATH", root.join("bin"))
            .env(
                "EXPECTED_VERSION",
                manifest["package"]["version"].as_str().unwrap(),
            )
            .env("EXPECTED_FILEMAP", &exe);
        cmd
    };
    for args in [
        vec![],
        vec![OsStr::new("--version"), OsStr::new("extra")],
        vec![OsStr::new("unknown")],
        vec![OsStr::from_bytes(b"\xff")],
    ] {
        let mut child = command()
            .args(&args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(b"payload\n").unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(9), "{out:?}");
        assert_eq!(out.stderr, b"judge rejected\n");
        let mut expected = Vec::new();
        for arg in args {
            expected.extend_from_slice(arg.as_bytes());
            expected.push(0);
        }
        expected.extend_from_slice(b"payload\n");
        assert_eq!(out.stdout, expected);
    }
    for op in ["impact-summary", "endpoint-tests", "cost-inputs-v1"] {
        let out = command().args([op, "extra"]).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        let kind = if op == "impact-summary" {
            "FILEMAP impact"
        } else {
            "query"
        };
        assert_eq!(
            out.stderr,
            format!("E_USAGE: {op} reads one {kind} from stdin\n").as_bytes()
        );
    }
    let out = command().env("PATH", root).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert!(out.stderr.starts_with(b"chrono-harness: "), "{out:?}");
}

#[cfg(all(test, not(verus_keep_ghost)))]
struct CostQuery {
    root: tempfile::TempDir,
    replies: std::collections::BTreeMap<String, String>,
}

#[cfg(all(test, not(verus_keep_ghost)))]
impl CostQuery {
    fn new() -> Self {
        use std::fs;
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        let bin = root.join("bin");
        fs::create_dir(&bin).unwrap();
        let runner = std::path::Path::new(env!("CARGO_BIN_EXE_chrono-test-filemap-runner"));
        std::os::unix::fs::symlink(runner, bin.join("chrono-harness")).unwrap();
        std::os::unix::fs::symlink(
            env!("CARGO_BIN_EXE_chrono-test-registration"),
            bin.join("chrono-judge-registration"),
        )
        .unwrap();
        let replies =
            serde_json::from_str(include_str!("fixtures/cost-registration-replies.json")).unwrap();
        Self {
            root: temp,
            replies,
        }
    }

    fn request(&self, impact: &serde_json::Value) -> serde_json::Value {
        use serde_json::json;
        let root = self.root.path();
        let bin = root.join("bin");
        let base = json!({"commit":"a".repeat(40),"tree":"d".repeat(40),"root":root});
        let endpoint = json!({"commit":"b".repeat(40),"tree":"c".repeat(40),"root":root});
        json!({
            "request_id":"cost-check","base":base,"candidate":endpoint,"delta":impact["delta"],
            "impact":impact,"prior_results":[{"outputs":{"impact":impact}}],"registries":{"digest":"registry"},"context":{"sha256":"context"},
            "observations":{"environment":{"effective":{"PATH":bin}}}
        })
    }

    fn invoke(&self, operation: &str, input: &[u8]) -> std::process::Output {
        let root = self.root.path();
        let bin = root.join("bin");
        let runner = std::path::Path::new(env!("CARGO_BIN_EXE_chrono-test-filemap-runner"));
        use std::io::Write;
        use std::process::{Command, Stdio};
        let executable = runner
            .with_file_name("chrono-judge-filemap")
            .canonicalize()
            .unwrap();
        let mut child = Command::new(&executable)
            .arg(operation)
            .env("EXPECTED_FILEMAP", &executable)
            .env("PATH", &bin)
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        child.wait_with_output().unwrap()
    }

    fn query(
        &self,
        op: &str,
        req: &serde_json::Value,
        policy: &serde_json::Value,
        reply: &str,
    ) -> serde_json::Value {
        use serde_json::json;
        use std::fs;
        let root = self.root.path();
        fs::write(root.join("cost-request"), serde_json::to_vec(req).unwrap()).unwrap();
        fs::write(root.join("cost-reply"), &self.replies[reply]).unwrap();
        let envelope = json!({"request":req,"protocol":policy});
        let out = self.invoke(op, &serde_json::to_vec(&envelope).unwrap());
        assert!(out.status.success() && out.stderr.is_empty(), "{:?}", out);
        let value: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(value["request_id"], "cost-check");
        value
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
fn check_packed_cost(packed: &serde_json::Value, plain: &[u8], digest: &str) {
    use serde_json::json;
    let fixture = CostQuery::new();
    let run = |req: &serde_json::Value, reply: &str| {
        fixture.query(
            "cost-inputs-v1",
            req,
            &json!({"timeout_seconds":30,"stdout_limit_bytes":100000}),
            reply,
        )
    };
    let mut request = fixture.request(packed);
    let result = run(&request, "complete");
    let expected = chrono_judge_filemap::impact_summary(plain).unwrap();
    assert_eq!(expected["tests"], json!(["test:t"]));
    assert_eq!(result["result"]["Ok"]["impact"], expected);
    assert_eq!(
        result["outputs"]["git_facts"]["generation"],
        json!(u64::MAX)
    );

    let mut other = packed.clone();
    *other.pointer_mut(digest).unwrap() = json!("wrong");
    request["prior_results"]
        .as_array_mut()
        .unwrap()
        .push(json!({"outputs":{"impact":other}}));
    let conflict = run(&request, "complete");
    assert_eq!(
        conflict["result"]["Err"],
        "E_IMPACT: missing or conflicting bound FILEMAP output"
    );
    assert_eq!(conflict["outputs"], result["outputs"]);

    request["impact"] = other;
    request.as_object_mut().unwrap().remove("prior_results");
    let damaged = run(&request, "complete");
    let reason = damaged["result"]["Err"].as_str().unwrap();
    assert!(
        reason.starts_with("E_IMPACT: ") && reason.contains("digest mismatch"),
        "{reason}"
    );
    assert_eq!(damaged["outputs"], result["outputs"]);
    assert_eq!(
        run(&request, "error")["result"]["Err"],
        "registration rejected"
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn cost_delegation_uses_first_file_and_checks_the_original_command_frame() {
    use serde_json::json;
    use std::fs;
    let fixture = CostQuery::new();
    let root = fixture.root.path();
    let name = "chrono-judge-registration";
    fs::create_dir(root.join("other")).unwrap();
    std::os::unix::fs::symlink(
        env!("CARGO_BIN_EXE_chrono-test-registration"),
        root.join("other").join(name),
    )
    .unwrap();
    let protocol = json!({"timeout_seconds":30,"stdout_limit_bytes":100000});
    let mut request = fixture.request(&json!({"delta":[]}));
    let run = |req: &serde_json::Value| fixture.query("cost-inputs-v1", req, &protocol, "error");
    let path = "/observations/environment/effective/PATH";
    *request.pointer_mut(path).unwrap() = json!("missing");
    let mut malformed = request.clone();
    malformed["observations"]["environment"]["effective"]["BAD"] = json!(false);
    assert_eq!(
        run(&malformed)["result"]["Err"],
        "executable not found: chrono-judge-registration"
    );
    *malformed.pointer_mut(path).unwrap() = json!("bin");
    let failure = run(&malformed);
    assert!(
        failure["result"]["Err"]
            .as_str()
            .unwrap()
            .contains("invalid type: boolean"),
        "{failure}"
    );
    assert_eq!(failure["outputs"], json!({}));
    assert!(!root.join("selected-program").exists());
    assert_eq!(
        run(&request)["result"]["Err"],
        "executable not found: chrono-judge-registration"
    );
    assert!(!root.join("selected-program").exists());
    for (search, dir) in [("missing:other:bin", "other"), ("bin:other", "bin")] {
        *request.pointer_mut(path).unwrap() = json!(search);
        assert_eq!(run(&request)["result"]["Err"], "registration rejected");
        assert_eq!(
            fs::read(root.join("selected-program")).unwrap(),
            root.join(dir).join(name).as_os_str().as_encoded_bytes()
        );
    }
    let frame = root.join("command-frame");
    for (code, stdout, stderr, body, reason) in [
        (
            9,
            1,
            0,
            b"".as_slice(),
            "E_PROTOCOL: command stream lengths differ",
        ),
        (0, 0, 0, b"x", "E_PROTOCOL: command stream lengths differ"),
        (9, 3, 2, b"out \n", "filemap-views exited 9"),
        (9, 3, 4, b"outbad\n", "bad"),
        (9, 0, 1, b"\xff", "invalid utf-8"),
    ] {
        let mut bytes = serde_json::to_vec(
            &json!({"exit_code":code,"stdout_length":stdout,"stderr_length":stderr}),
        )
        .unwrap();
        bytes.push(b'\n');
        bytes.extend_from_slice(body);
        fs::write(&frame, bytes).unwrap();
        let out = run(&request);
        assert!(
            out["result"]["Err"].as_str().unwrap().starts_with(reason),
            "{out}"
        );
        assert_eq!(out["outputs"], json!({}));
    }
    fs::write(frame, b"{}\n").unwrap();
    assert!(
        run(&request)["result"]["Err"]
            .as_str()
            .unwrap()
            .contains("missing field")
    );
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn cost_preparation_binds_prior_impacts_and_registration_reply() {
    use serde_json::json;
    use std::fs;
    let fixture = CostQuery::new();
    let root = fixture.root.path();
    let (impact, _) = chrono_judge_filemap::produce(
        &support::views("standard", "standard"),
        &[support::delta("src.bin")],
        support_classification::reply(&["src.bin"]),
    );
    let impact = serde_json::to_value(impact).unwrap();
    let matched = json!({"outputs":{"impact":impact}});
    let absent = json!({"outputs":{}});
    let mut changed = matched.clone();
    changed["outputs"]["impact"]["limits"] = json!(["different"]);
    let request = fixture.request(&impact);
    let base = &request["base"];
    let endpoint = &request["candidate"];
    let protocol = json!({"timeout_seconds":30,"stdout_limit_bytes":100000});
    let invoke = |operation: &str, input: &[u8]| fixture.invoke(operation, input);
    let query = |op: &str, req: &serde_json::Value, policy: &serde_json::Value, reply: &str| {
        fixture.query(op, req, policy, reply)
    };
    let prepare = |prior: serde_json::Value, delta: &serde_json::Value, reply: &str| {
        let mut req = request.clone();
        req["prior_results"] = prior;
        req["delta"] = delta.clone();
        query("cost-data-v1", &req, &protocol, reply)
    };
    for prior in [json!([matched]), json!([absent, matched, matched, absent])] {
        let out = prepare(prior, &impact["delta"], "complete");
        assert_eq!(out["request_id"], "cost-check");
        assert_eq!(out["result"]["Ok"]["base"]["nodes"], json!(["before"]));
        assert_eq!(out["result"]["Ok"]["candidate"]["nodes"], json!(["after"]));
        assert_eq!(out["result"]["Ok"]["impact"]["delta"], impact["delta"]);
        assert_eq!(out["outputs"]["git_facts"]["generation"], json!(u64::MAX));
    }
    let binding_error = "E_IMPACT: missing or conflicting bound FILEMAP output";
    for prior in [
        json!([]),
        json!([absent]),
        json!([changed, matched]),
        json!([matched, changed, matched]),
        json!([matched, changed]),
    ] {
        assert_eq!(
            prepare(prior, &impact["delta"], "complete")["result"]["Err"],
            binding_error
        );
    }
    assert_eq!(
        prepare(json!([matched]), &json!([]), "complete")["result"]["Err"],
        binding_error
    );
    let mut conflicting_delta = impact["delta"].clone();
    conflicting_delta[0]["old_mode"] = json!("100755");
    assert_eq!(
        prepare(json!([matched]), &conflicting_delta, "complete")["result"]["Err"],
        binding_error
    );
    let response = |case| prepare(json!([matched]), &impact["delta"], case);
    let delegated = query("cost-inputs-v1", &request, &protocol, "complete");
    assert_eq!(delegated, response("complete"));
    assert_eq!(
        delegated["result"]["Ok"]["binding"],
        json!({"base":base["commit"],"candidate":endpoint["commit"],
            "candidate_tree":endpoint["tree"],"registry_digest":"registry","context_digest":"context"})
    );
    assert_eq!(response("no_facts")["outputs"], json!({}));
    assert_eq!(response("null_facts")["outputs"], json!({"git_facts":null}));
    let wrong = response("wrong");
    assert_eq!(
        wrong["result"]["Err"],
        "E_PROTOCOL: registration query identity"
    );
    assert_eq!(wrong["outputs"], json!({}));
    let invalid = response("invalid_error");
    assert_eq!(invalid["result"]["Err"], "invalid registration error");
    assert_eq!(invalid["outputs"]["git_facts"]["observed"], true);
    let error = response("error");
    assert_eq!(error["result"]["Err"], "registration rejected");
    assert_eq!(error["outputs"]["git_facts"]["observed"], true);
    for (case, key) in [
        ("identity", "request_id"),
        ("diagnostic", "error"),
        ("nested", "cost"),
    ] {
        let out = response(case);
        assert!(
            out["result"]["Err"]
                .as_str()
                .is_some_and(|reason| reason.contains(&format!("duplicate JSON member {key}"))),
            "{case}: {out}"
        );
        assert_eq!(out["outputs"], json!({}));
    }

    for (input, reason) in [("{", "EOF"), ("{}", "invalid type")] {
        let out = invoke("cost-inputs-v1", input.as_bytes());
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(reason),
            "{out:?}"
        );
    }
    let mut incomplete = request.clone();
    incomplete.as_object_mut().unwrap().remove("prior_results");
    let missing = query("cost-inputs-v1", &incomplete, &protocol, "complete");
    assert_eq!(missing["result"]["Err"], "missing prior results");
    assert_eq!(missing["outputs"], delegated["outputs"]);
    incomplete["impact"] = json!(null);
    let malformed = query("cost-inputs-v1", &incomplete, &protocol, "complete");
    assert!(
        malformed["result"]["Err"]
            .as_str()
            .unwrap()
            .starts_with("E_IMPACT: invalid type")
    );
    assert_eq!(malformed["outputs"], delegated["outputs"]);
    assert_eq!(
        query("cost-inputs-v1", &incomplete, &protocol, "error"),
        error
    );
    assert_eq!(
        query("cost-inputs-v1", &incomplete, &protocol, "wrong"),
        wrong
    );
    fs::write(root.join("reject-command"), b"").unwrap();
    for (limits, reason) in [
        (json!({}), "invalid protocol timeout"),
        (
            json!({"timeout_seconds":30,"stdout_limit_bytes":-1}),
            "invalid protocol output bound",
        ),
        (protocol.clone(), "delegation rejected"),
    ] {
        assert_eq!(
            query("cost-inputs-v1", &incomplete, &limits, "error"),
            json!({"request_id":"cost-check","outputs":{},"result":{"Err":reason}})
        );
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn changed_file_references_require_the_same_path_kind_and_target() {
    use serde_json::json;
    for side in ["base", "candidate"] {
        for (path, kind, target, exact) in [
            ("doc.txt", "test-execution", "test:t", true),
            ("src.bin", "test-execution", "test:t", false),
            ("doc.txt", "compile", "test:t", false),
            ("doc.txt", "test-execution", "test:other", false),
        ] {
            let mut views = support::views("standard", "standard");
            let r = if side == "base" {
                &mut views.base
            } else {
                &mut views.candidate
            };
            r.workflow["stability"] = json!([{"id":"doc","paths":["doc.txt"],"tests":["t"]}]);
            let row = r.filemap["files"]
                .as_array_mut()
                .unwrap()
                .iter_mut()
                .find(|f| f["path"] == path)
                .unwrap();
            row["edges"]
                .as_array_mut()
                .unwrap()
                .push(json!({"kind":kind,"to":target}));
            let (impact, _) = chrono_judge_filemap::produce(
                &views,
                &[support::delta("doc.txt")],
                support_classification::reply(&["doc.txt"]),
            );
            let sources: Vec<_> = impact
                .seed_causes
                .iter()
                .filter(|seed| seed.node == "file:doc.txt" && seed.reason == "edge-change")
                .map(|seed| seed.reference.as_str())
                .collect();
            assert_eq!(
                sources.contains(&"/impact/workflow/requirements/0"),
                !exact,
                "{side} {path} {kind} {target} {sources:?}"
            );
            assert_eq!(
                sources.contains(&"/records/filemap/files/doc.txt"),
                path == "doc.txt"
            );
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn relocated_stability_combines_both_registries_and_only_enabled_rule_paths() {
    use serde_json::json;
    let old = ".chrono-harness/workflow.json";
    let new = ".chrono-harness/next.json";
    for (base, candidate) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut views = support::views("standard", "standard");
        for (r, enabled) in [(&mut views.base, base), (&mut views.candidate, candidate)] {
            r.workflow["stability"] = json!([{"id":"hold","paths":["doc.txt"],"tests":["t"]}]);
            r.workflow["semantic_changes_require_integration"] = json!(enabled);
            r.workflow["integration"]["tests"] = json!(["t"]);
            r.workflow["migrations"] =
                json!([{"id":"convert","from_version":1,"to_version":2,"test":"t"}]);
        }
        let run = |views: &chrono_judge_filemap::registration::Views| {
            chrono_judge_filemap::produce(
                views,
                &[support::delta("src.bin")],
                Ok(json!({"rule_paths":["src.bin","src.bin"]})),
            )
            .0
            .workflow
        };
        let unchanged = run(&views);
        assert_eq!(unchanged["integration_required"], base || candidate);
        assert_eq!(
            unchanged["requirements"].as_array().unwrap().len(),
            if base || candidate { 2 } else { 0 }
        );
        views.candidate.config["registries"]["workflow"] = json!(new);
        for version in [1, 2] {
            views
                .candidate
                .original_schemas
                .insert("workflow".into(), (new.into(), version));
            let selection = run(&views);
            let paths = if base || candidate {
                json!([new, old, "src.bin"])
            } else {
                json!([new, old])
            };
            assert_eq!(selection["trigger_paths"], paths);
            let rows = selection["requirements"].as_array().unwrap();
            let migrations = if version == 2 { 2 } else { 0 };
            assert_eq!(rows.len(), migrations + 4);
            for (i, side, registry) in [(0, "base", old), (1, "candidate", new)] {
                if migrations > 0 {
                    assert_eq!(rows[i]["reason"], "schema-migration");
                    assert_eq!(rows[i]["endpoint"], side);
                    assert_eq!(rows[i]["trigger_paths"], json!([new, old]));
                }
                let stability = &rows[migrations + i];
                assert_eq!(stability["reason"], "stability");
                assert_eq!(stability["endpoint"], side);
                assert_eq!(stability["trigger_paths"], json!([registry]));
                let integration = &rows[migrations + 2 + i];
                assert_eq!(integration["reason"], "integration");
                assert_eq!(integration["endpoint"], side);
                assert_eq!(integration["trigger_paths"], paths);
            }
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn simultaneous_schema_changes_keep_role_endpoint_and_migration_pointer_order() {
    use serde_json::json;
    let mut views = support::views("standard", "standard");
    for role in ["projects", "config"] {
        views.candidate.original_schemas.get_mut(role).unwrap().1 = 2;
    }
    let first = json!({"id":"first","from_version":1,"to_version":2,"test":"t"});
    let other = json!({"id":"other","from_version":1,"to_version":3,"test":"t"});
    let last = json!({"id":"last","from_version":1,"to_version":2,"test":"t"});
    let omitted = json!({"id":"absent","from_version":1,"to_version":2});
    views.base.workflow["migrations"] = json!([first, other, last, omitted]);
    views.candidate.workflow["migrations"] = json!([other, last, omitted, first]);
    let (impact, findings) =
        chrono_judge_filemap::produce(&views, &[], support_classification::reply(&[]));
    assert!(findings.is_empty(), "{findings:?}");
    let selection = &impact.workflow;
    let config = ".chrono-harness/config.json";
    let projects = ".chrono-harness/projects.json";
    assert_eq!(
        selection["schema_transitions"],
        json!([
            {"registry":"config","before":{"path":config,"version":1},"after":{"path":config,"version":2}},
            {"registry":"projects","before":{"path":projects,"version":1},"after":{"path":projects,"version":2}}
        ])
    );
    let rows = selection["requirements"].as_array().unwrap();
    assert_eq!(rows.len(), 10);
    for (group, path) in [config, projects].into_iter().enumerate() {
        for (slot, (side, index)) in [("base", 0), ("base", 2), ("candidate", 1), ("candidate", 3)]
            .into_iter()
            .enumerate()
        {
            let row = &rows[group * 4 + slot];
            assert_eq!(row["endpoint"], side);
            assert_eq!(row["pointer"], format!("/migrations/{index}/test"));
            assert_eq!(row["trigger_paths"], json!([path]));
            assert_eq!(row["tests"], json!(["test:t"]));
        }
    }
    for (row, endpoint) in rows[8..].iter().zip(["base", "candidate"]) {
        assert_eq!(row["reason"], "integration");
        assert_eq!(row["endpoint"], endpoint);
        assert_eq!(row["trigger_paths"], json!([config, projects]));
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn findings_keep_the_first_workflow_declaration_of_the_same_edge() {
    use serde_json::json;

    let mut endpoints = support::views("standard", "standard");
    endpoints.candidate.workflow["stability"] = json!([
        {"id":"hold","paths":["src.bin"],"tests":["missing"]},
        {"id":"also-hold","paths":["src.bin"],"tests":["missing"]}
    ]);
    let delta = [support::delta("src.bin")];
    let (impact, findings) = chrono_judge_filemap::produce(
        &endpoints,
        &delta,
        support_classification::reply(&["src.bin"]),
    );
    let finding = findings
        .iter()
        .find(|f| f.code == "E_DANGLING_EDGE")
        .unwrap();
    assert_eq!(
        finding.delta_refs,
        ["/registries/candidate/workflow/stability/0"]
    );
    assert!(
        impact
            .seed_causes
            .iter()
            .any(|seed| seed.reference == "/impact/workflow/requirements/0")
    );
}

#[cfg(verus_keep_ghost)]
#[path = "support/mixed.rs"]
mod mixed_fixture;

#[cfg(verus_keep_ghost)]
#[path = "support/registration.rs"]
mod registration_fixture;

#[cfg(verus_keep_ghost)]
#[path = "support/runner.rs"]
mod runner_fixture;

#[cfg(verus_keep_ghost)]
mod cost_binding {
    use super::policy::cost_inputs::{PriorImpact, prior_impacts_match};
    use vstd::prelude::*;

    verus! {
    pub struct Row(pub Option<u8>);
    impl PriorImpact for Row {
        open spec fn comparison(&self, expected: &Self) -> Option<bool> {
            match self.0 { Some(value) => Some(expected.0 == Some(value)), None => None }
        }

        fn compare_impact(&self, expected: &Self) -> (result: Option<bool>) {
            match self.0 { Some(value) => Some(expected.0 == Some(value)), None => None }
        }
    }

    fn only_agreeing_producers_bind_the_cost_input() {
        let expected = Row(Some(2));
        let none: [Row; 0] = [];
        let unrelated = [Row(None), Row(None)];
        let matches = [Row(None), Row(Some(2)), Row(Some(2)), Row(None)];
        let first = [Row(Some(3)), Row(Some(2))];
        let middle = [Row(Some(2)), Row(Some(3)), Row(Some(2))];
        let last = [Row(Some(2)), Row(Some(3))];
        let a = prior_impacts_match(&none, &expected);
        let b = prior_impacts_match(&unrelated, &expected);
        let c = prior_impacts_match(&matches, &expected);
        let d = prior_impacts_match(&first, &expected);
        let e = prior_impacts_match(&middle, &expected);
        let f = prior_impacts_match(&last, &expected);
        assert forall |i:int| 0 <= i < unrelated.len() implies
            (#[trigger] unrelated@[i].comparison(&expected)) == None::<bool> by {
            if i == 0 { assert(unrelated@[0].0 == None::<u8>); } else { assert(i == 1); }
        }
        assert(matches@[1].comparison(&expected) == Some(true));
        assert forall |i:int| 0 <= i < matches.len() implies
            (#[trigger] matches@[i].comparison(&expected)) != Some(false) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else { assert(i == 3); }
        }
        assert(first@[0].comparison(&expected) == Some(false));
        assert(middle@[1].comparison(&expected) == Some(false));
        assert(last@[1].comparison(&expected) == Some(false));
        assert(!a && !b && c && !d && !e && !f);
    }
    }
}

mod release_observation {
    #[cfg(not(verus_keep_ghost))]
    use verus_builtin_macros::verus;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    verus! {
    pub fn release_workflow() -> &'static str {
        include_str!("../../../.github/workflows/release.yml")
    }

    pub fn probe_before_upload(probe: usize, upload: usize) -> (valid: bool)
        ensures valid == (probe < upload),
    {
        probe < upload
    }

    pub fn expected_text() -> (value: &'static str)
        ensures value@ == "chrono-filemap-impact/v6"@,
    { "chrono-filemap-impact/v6" }

    pub fn accepts(exit: i32, error_bytes: u64, reached: Option<usize>, schema_matches: bool) -> (accepted: bool)
        ensures accepted == (exit == 2 && error_bytes > 0 && reached == Some(0usize) && schema_matches),
    {
        exit == 2 && error_bytes > 0 && reached == Some(0usize) && schema_matches
    }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(super) fn evaluate_observations() -> Result<(), String> {
        let arguments: Vec<_> = std::env::args().skip(1).collect();
        if arguments == ["--build"] {
            return release_build::build().map_err(|e| e.to_string());
        }
        observe(&arguments)
    }

    #[cfg(all(test, not(verus_keep_ghost)))]
    #[test]
    fn release_upload_requires_the_deployed_probe() {
        fn accepted(steps: &[serde_yaml::Value]) -> bool {
            let probe = steps.iter().position(|step| {
                step["env"]["PLATFORM"] == "${{ matrix.platform }}"
                    && step["env"]["CARGO_TARGET_DIR"] == "${{ runner.temp }}/target"
                    && step["run"].as_str().is_some_and(|script| {
                        script.lines().map(str::trim).eq([
                            "set -euo pipefail",
                            "cargo build --release --locked --manifest-path crates/judge-filemap/Cargo.toml",
                            "cargo run --quiet --release --locked --manifest-path crates/judge-filemap-tests/Cargo.toml --example release_observation -- --build",
                        ])
                    })
            });
            let upload = steps.iter().position(|step| {
                step["uses"]
                    .as_str()
                    .is_some_and(|action| action.starts_with("actions/upload-artifact@"))
                    && step["with"]["path"] == "${{ runner.temp }}/dist/"
                    && step["with"]["name"] == "${{ matrix.platform }}"
                    && step["with"]["if-no-files-found"] == "error"
            });
            probe
                .zip(upload)
                .is_some_and(|(p, u)| probe_before_upload(p, u))
        }

        let workflow: serde_yaml::Value = serde_yaml::from_str(release_workflow()).unwrap();
        let steps = workflow["jobs"]["build"]["steps"].as_sequence().unwrap();
        assert!(accepted(steps));
        let mut reversed = steps.clone();
        reversed.reverse();
        assert!(!accepted(&reversed));
        let mut missing = steps.clone();
        missing.retain(|s| s["run"].is_null());
        assert!(!accepted(&missing));
        let mut redirected = steps.clone();
        for step in &mut redirected {
            if step["with"]["path"].is_string() {
                step["with"]["path"] = "unverified".into();
            }
        }
        assert!(!accepted(&redirected));
    }

    #[cfg(not(verus_keep_ghost))]
    fn observe(arguments: &[String]) -> Result<(), String> {
        let [exit, error_file, output_file] = arguments else {
            return Err("usage: release_observation EXIT ERROR_FILE OUTPUT_FILE".into());
        };
        let exit = exit.parse::<i32>().map_err(|e| e.to_string())?;
        let error_bytes = std::fs::metadata(error_file)
            .map_err(|e| e.to_string())?
            .len();
        let output = std::fs::read(output_file).map_err(|e| e.to_string())?;
        let mut results =
            serde_json::Deserializer::from_slice(&output).into_iter::<serde_json::Value>();
        let mut admitted = false;
        for result in &mut results {
            let result = result.map_err(|e| e.to_string())?;
            let reached = result
                .get("reached")
                .and_then(serde_json::Value::as_array)
                .map(Vec::len);
            let schema = result.get("schema").and_then(serde_json::Value::as_str);
            admitted = accepts(exit, error_bytes, reached, schema == Some(expected_text()));
        }
        if admitted {
            Ok(())
        } else {
            Err(format!("unexpected release observation for {arguments:?}"))
        }
    }

    #[cfg(not(verus_keep_ghost))]
    mod release_build {
        use std::{
            env, fs,
            io::Write,
            path::{Path, PathBuf},
            process::{Command, Stdio},
        };
        type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
        type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;
        fn exercise(binary: &Path, temp: &Path, run: &mut Run<'_>) -> Result<()> {
            let mut cmd = Command::new(binary);
            cmd.arg("--version");
            let (code, stdout, stderr) = run(&mut cmd, b"")?;
            std::io::stdout().write_all(&stdout)?;
            std::io::stderr().write_all(&stderr)?;
            if code != 0 {
                return Err(format!("{cmd:?} exited {code}").into());
            }
            let mut cmd = Command::new(binary);
            cmd.arg("impact-summary");
            let (code,stdout,stderr)=run(&mut cmd,b"{\"schema\":\"chrono-filemap-impact/v6\",\"workflow\":null,\"delta\":[],\"records\":{},\"changes\":[],\"nodes\":{},\"edges\":[],\"seed_causes\":[],\"closure\":{\"reached\":{},\"predecessors\":{},\"traversed\":[]},\"tests\":[],\"retired_tests\":[],\"required_tests\":[],\"judges\":[],\"historical_context\":[],\"historical_ambiguities\":[],\"limits\":[]}\n")?;
            fs::write(temp.join("impact-result"), stdout)?;
            std::io::stderr().write_all(&stderr)?;
            if code != 0 {
                return Err(format!("{cmd:?} exited {code}").into());
            }
            let mut cmd = Command::new(binary);
            cmd.arg("impact-summary");
            let (code, stdout, stderr) = run(&mut cmd, b"{}\n")?;
            std::io::stdout().write_all(&stdout)?;
            fs::write(temp.join("impact-error"), &stderr)?;

            let path = |file: &str| {
                temp.join(file)
                    .into_os_string()
                    .into_string()
                    .map_err(|_| "release path must be UTF-8")
            };
            super::observe(&[
                code.to_string(),
                path("impact-error")?,
                path("impact-result")?,
            ])?;
            Ok(())
        }

        pub(super) fn build() -> Result<()> {
            let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
            let root = PathBuf::from(env::var("CARGO_TARGET_DIR")?).join("release");
            let binary = root.join("chrono-judge-filemap");
            exercise(&binary, &temp, &mut |cmd, input| {
                let mut child = cmd
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()?;
                let write = child.stdin.take().unwrap().write_all(input);
                let out = child.wait_with_output()?;
                write?;
                Ok((
                    out.status.code().ok_or("child terminated by signal")?,
                    out.stdout,
                    out.stderr,
                ))
            })?;
            let dist = temp.join("dist");
            fs::create_dir(&dist)?;
            let platform = env::var("PLATFORM")?;
            fs::copy(
                binary,
                dist.join(format!("chrono-judge-filemap-{platform}")),
            )?;

            Ok(())
        }

        #[test]
        fn release_calls_use_the_actual_sample_and_check_outputs() -> Result<()> {
            let owner = tempfile::tempdir()?;
            let temp = owner.path();
            let binary = Path::new("/release/program");
            let mut calls = 0;
            let mut mock = |cmd: &mut Command, input: &[u8]| -> Result<_> {
                calls += 1;
                assert_eq!(cmd.get_program(), binary);
                match calls {
                    1 => {
                        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--version"]);
                        assert_eq!(input, b"");
                        Ok((0, b"".to_vec(), b"".to_vec()))
                    }
                    2 => {
                        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["impact-summary"]);
                        let request: serde_json::Value = serde_json::from_slice(input)?;
                        assert_eq!(
                            request["schema"],
                            serde_json::json!("chrono-filemap-impact/v6")
                        );
                        Ok((
                            0,
                            b"{\"schema\":\"chrono-filemap-impact/v6\",\"reached\":[]}".to_vec(),
                            b"".to_vec(),
                        ))
                    }
                    3 => {
                        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["impact-summary"]);
                        assert_eq!(input, b"{}\n");
                        Ok((2, b"".to_vec(), b"bad\n".to_vec()))
                    }
                    _ => panic!("unexpected release process"),
                }
            };
            exercise(binary, temp, &mut mock)?;
            assert_eq!(calls, 3);
            let mut failed = 0;
            let result = exercise(binary, temp, &mut |_, _| {
                failed += 1;
                Ok((7, Vec::new(), Vec::new()))
            });
            assert!(result.is_err());
            assert_eq!(failed, 1);
            Ok(())
        }
    }
}

#[cfg(all(not(verus_keep_ghost), not(test)))]
fn main() -> Result<(), String> {
    release_observation::evaluate_observations()
}

verus! {

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_accepts_the_expected_observations_only() {
    let accepted = release_observation::accepts(2, 4, Some(0), true);
    assert(accepted);
    let refused_1 = release_observation::accepts(0, 4, Some(0), true);
    assert(!refused_1);
    let refused_2 = release_observation::accepts(2, 0, Some(0), true);
    assert(!refused_2);
    let refused_3 = release_observation::accepts(2, 4, None, true);
    assert(!refused_3);
    let refused_4 = release_observation::accepts(2, 4, Some(1), true);
    assert(!refused_4);
    let refused_5 = release_observation::accepts(2, 4, Some(0), false);
    assert(!refused_5);
}

#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;

#[cfg(verus_keep_ghost)]
proof fn unique_report_name(
    names: Seq<&str>, nodes: Set<usize>, causes: spec_fn(usize) -> Set<Seq<u8>>,
    node: usize, reported: Set<Seq<u8>>,
)
    requires policy::ordered_names(names), node < names.len(),
        forall|i: usize| nodes.contains(i) ==> i < names.len(),
    ensures
        nodes.map(|i: usize| (names[i as int].spec_bytes(), causes(i)))
            .contains((names[node as int].spec_bytes(), reported))
        <==> nodes.contains(node) && causes(node) == reported,
{
    let row = |i: usize| (names[i as int].spec_bytes(), causes(i));
    let requested = (names[node as int].spec_bytes(), reported);
    if nodes.map(row).contains(requested) {
        let i = choose|i: usize| nodes.contains(i) && row(i) == requested;
        if i < node {
            policy::byte_lt_strict(names[i as int].spec_bytes(),names[node as int].spec_bytes());
        } else if node < i {
            policy::byte_lt_strict(names[node as int].spec_bytes(),names[i as int].spec_bytes());
        }
        assert(i == node);
    } else if nodes.contains(node) && causes(node) == reported {
        assert(row(node) == requested);
        assert(nodes.map(row).contains(row(node)));
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn classification_preserves_requested_surfaces_and_the_first_error() {
    use policy::document_policy::{changed_surface, named_document, read_pair};
    expect(changed_surface(false, 7u8).is_none());
    expect(changed_surface(true, 7u8) == Some(7));
    expect(!named_document(0));
    expect(named_document(1));

    let first = read_pair(Err::<u8, u8>(1), || requires false, {
        expect(false);
        Err::<u16, u8>(2)
    });
    expect(matches!(first, Err(1)));
    let second = read_pair(Ok(7u8), || -> (r: Result<u8, u8>) ensures r == Err(2), { Err(2) });
    expect(matches!(second, Err(2)));
    let pair = read_pair(Ok(7u8), || -> (r: Result<u8, u8>) ensures r == Ok(11), { Ok(11) });
    expect(matches!(pair, Ok((7, 11))));
}

/// Different endpoint blobs, duplicate requests, role collisions, and external
/// reads all affect the actual document delivered to the mixed classifier.
#[cfg(verus_keep_ghost)]
fn semantic_document_readers_use_the_selected_endpoint() {
    use policy::document_policy::{Side, Source, path_available, select_source};
    let available_2 = path_available(Side::Base,true,true,false);
    assert(available_2);
    let available_3 = path_available(Side::Candidate,true,true,false);
    assert(!available_3);
    let available_4 = path_available(Side::Base,true,false,true);
    assert(!available_4);
    let available_5 = path_available(Side::Candidate,true,false,true);
    assert(available_5);
    let available_6 = path_available(Side::Candidate,false,true,true);
    assert(!available_6);
    let source_7 = select_source(Side::Base,false,false,true,true,true,true,true);
    assert(source_7 is Invalid);
    let source_8 = select_source(Side::Candidate,true,true,true,true,true,true,true);
    assert(source_8 is Invalid);
    let source_9 = select_source(Side::Base,true,false,true,false,false,false,false);
    assert(source_9 is Config);
    let source_10 = select_source(Side::Base,true,false,true,true,false,false,false);
    assert(source_10 is Judges);
    let source_11 = select_source(Side::Candidate,true,false,true,true,true,false,false);
    assert(source_11 is Projects);
    let source_12 = select_source(Side::Base,true,false,true,true,true,true,false);
    assert(source_12 is Filemap);
    let source_13 = select_source(Side::Candidate,true,false,true,true,true,true,true);
    assert(source_13 is Workflow);
    let before = select_source(Side::Base,true,false,false,false,false,false,false);
    let after = select_source(Side::Candidate,true,false,false,false,false,false,false);
    assert(before matches Source::Read(label) && label@ == "base"@);
    assert(after matches Source::Read(label) && label@ == "candidate"@);
}

/// A queried name may only be reported with the IDs of its own FIFO searches.
#[cfg(verus_keep_ghost)]
fn published_names_have_exactly_the_reaching_seed_ids(
    t: &policy::Topology, seeds: &[policy::Seed], node: usize, reported: Ghost<Set<Seq<u8>>>,
)
    requires policy::seed_topology_matches(t,seeds@), node < t.names.len(),
{
    broadcast use {policy::all_members_membership, policy::all_causes_membership};
    let result = policy::publish_closure(t,seeds);
    proof {
        let visits = |s: int| policy::seed_order(t,s).to_set();
        let nodes = policy::all_members(seeds.len() as int,visits).filter(|i:usize| i < t.names.len());
        let causes = |i:usize| policy::all_causes(seeds@,seeds.len() as int,visits,i);
        unique_report_name(t.names@,nodes,causes,node,reported@);
        let row = (t.names@[node as int].spec_bytes(), reported@);
        assert(policy::reached_rows(result.reached.view()).contains(row) <==>
            ((exists|s: int| 0 <= s < seeds.len() && (#[trigger] visits(s)).contains(node))
                && reported@ == causes(node)));
    }
}

#[cfg(verus_keep_ghost)]
fn published_edges_have_exactly_the_reaching_seed_ids(
    topology: &policy::Topology, seeds: &[policy::Seed],
    query: policy::Edge, earlier: usize, later: usize,
)
    requires policy::seed_topology_matches(topology, seeds@),
{
    broadcast use {policy::seed_edges_membership, policy::all_causes_membership, policy::name_members_membership};
    let result = policy::publish_closure(topology, seeds);
    let ghost rows = result.traversed@;
    let ghost reached = exists|s: int| 0 <= s < seeds.len()
        && policy::seed_edges(topology,s).contains(query);
    let ghost membership = |s: int| policy::seed_edges(topology,s);
    assert(reached == policy::visited_edge(topology, seeds.len() as int, query)) by {
        policy::all_members_membership(seeds.len() as int, membership, query);
        if reached {
            let s = choose|s: int| 0 <= s < seeds.len() && policy::seed_edges(topology,s).contains(query);
            assert(membership(s).contains(query));
        } else if policy::visited_edge(topology,seeds.len() as int,query) {
            let s = choose|s: int| 0 <= s < seeds.len() && #[trigger] membership(s).contains(query);
            assert(policy::seed_edges(topology,s).contains(query));
        }
    }
    assert(reached == (exists|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).edge == query));
    if earlier < result.traversed.len() {
        let ghost edge = rows[earlier as int].edge;
        assert(rows[earlier as int].seeds.keys().to_set() == policy::all_causes(
            seeds@, seeds.len() as int, |s: int| policy::seed_edges(topology,s), edge));
        if earlier < later && later < result.traversed.len() {
            proof {
                policy::edge_obeys_cmp();
                let keys = rows.map(|i: int, row: policy::TraversedEdge| row.edge);
                vstd::std_specs::btree::axiom_increasing_seq_meaning(keys);
                assert(keys[earlier as int].cmp_spec(&keys[later as int]) is Less);
            }
        }
    }
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn registration_trace_keeps_local_prefix_remote_rows_and_local_suffix() {
    use policy::registration_trace::{merge_trace, MergeError};
    let joined = merge_trace(vec![1u8, 2u8, 3u8], 1, vec![7u8, 8u8]);
    match joined {
        Ok(v) => { expect(v.len() == 5); expect(v[0] == 1 && v[1] == 7 && v[2] == 8 && v[3] == 2 && v[4] == 3); }
        Err(_) => expect(false),
    }
    expect(matches!(merge_trace(vec![3u8], 2, Vec::new()), Err(MergeError::MissingPrefix)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_reader_and_first_registration_error_are_preserved() {
    use policy::registration_trace::{MergeError::*, Reader, Selection, bind_traces, select_readers};
    expect(matches!(select_readers::<u8,u8>(Reader::Other(5), None),
        Ok(Selection::Original(Reader::Other(5)))));
    expect(matches!(select_readers::<u8,u8>(Reader::Null, Some(Reader::Null)), Ok(Selection::Original(Reader::Null))));
    expect(matches!(select_readers::<u8,u8>(Reader::Null, Some(Reader::Other(4))), Err(UnboundLocal)));
    expect(matches!(select_readers::<u8,u8>(Reader::Object(2), Some(Reader::Null)), Err(UnboundRegistration)));
    expect(matches!(select_readers::<u8,u8>(Reader::Object(2), Some(Reader::Object(7))), Ok(Selection::Bind(2,7))));
    expect(matches!(bind_traces::<u8>(false, None, 3, None), Err(MissingLocal)));
    expect(matches!(bind_traces::<u8>(false, Some(None), 3, None), Err(MissingRegistration)));
    expect(matches!(bind_traces::<u8>(false, Some(None), 3, Some(None)), Err(DifferentBinding)));
    expect(matches!(bind_traces::<u8>(true, Some(None), 3, Some(None)), Err(InvalidLocal)));
    expect(matches!(bind_traces::<u8>(true, Some(Some(Vec::new())), 3, Some(None)), Err(InvalidRegistration)));
    expect(matches!(bind_traces::<u8>(true, Some(Some(Vec::new())), 3, Some(Some(Vec::new()))), Err(MissingPrefix)));
    let joined = bind_traces(true, Some(Some(vec![1u8,2u8])), 1, Some(Some(vec![7u8,8u8])));
    match joined {
        Ok(rows) => expect(rows.len() == 4 && rows[0] == 1 && rows[1] == 7 && rows[2] == 8 && rows[3] == 2),
        Err(_) => expect(false),
    }
}

broadcast use vstd::string::group_string_axioms;

use policy::EndpointRole::*;

#[cfg_attr(not(verus_keep_ghost), test)]
fn registration_reply_identity_and_field_precedence_match_the_request() {
    use policy::{request_id_matches, reply_fields, ReplyFields};
    proof { reveal_strlit("A"); reveal_strlit("B"); vstd::string::is_ascii_spec_bytes("A"); vstd::string::is_ascii_spec_bytes("B"); assert("A".spec_bytes()[0] != "B".spec_bytes()[0]); }
    if !request_id_matches(None,None) || request_id_matches(None,Some(None))
        || request_id_matches(Some("A"),None) || request_id_matches(Some("A"),Some(None))
        || !request_id_matches(Some("A"),Some(Some("A")))
        || request_id_matches(Some("A"),Some(Some("B"))) { panic!(); }
    if !matches!(reply_fields(true,true,false,true,true,true), ReplyFields::ProviderError)
        || !matches!(reply_fields(false,true,false,true,true,true), ReplyFields::MissingFacts)
        || !matches!(reply_fields(false,false,false,true,false,false), ReplyFields::EnvironmentConflict)
        || !matches!(reply_fields(false,false,false,true,true,true), ReplyFields::EnvironmentConflict)
        || !matches!(reply_fields(false,true,true,true,true,false), ReplyFields::Views)
        || !matches!(reply_fields(false,true,true,true,false,true), ReplyFields::Views)
        || !matches!(reply_fields(false,false,false,false,false,false), ReplyFields::Views) { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn adapters_keep_the_first_reference_and_original_public_diagnostics() {
    use policy::equal_text;
    use policy::{diagnostic, evaluated_status, field_difference, FieldDifference};
    let original = diagnostic("bad syntax", None);
    let duplicate = diagnostic("ignored", Some(("a/b", "2 column 9")));
    proof {
        reveal_strlit("duplicate JSON member "); reveal_strlit("a/b"); reveal_strlit(" at line ");
        reveal_strlit("2 column 9"); reveal_strlit("duplicate JSON member a/b at line 2 column 9");
        assert("duplicate JSON member "@ + "a/b"@ + " at line "@ + "2 column 9"@ =~= "duplicate JSON member a/b at line 2 column 9"@);
    }
    if !equal_text(original.as_str(), "bad syntax") ||
        !equal_text(duplicate.as_str(), "duplicate JSON member a/b at line 2 column 9") ||
        !equal_text(evaluated_status(0), "pass") || !equal_text(evaluated_status(2), "fail") ||
        !matches!(field_difference(true,true), FieldDifference::Equal) ||
        !matches!(field_difference(false,true), FieldDifference::Members) ||
        !matches!(field_difference(false,false), FieldDifference::Leaf) { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn command_names_choose_the_public_consumer() {
    use policy::adapter_cli::{operation, Operation};
    proof {
        reveal_strlit("--version");
        reveal_strlit("cost-data-v1");
        reveal_strlit("evaluate-data-v1");
        reveal_strlit("impact-summary");
        reveal_strlit("endpoint-tests");
        reveal_strlit("closure-v1");
        reveal_strlit("collection-tests-v1");
        reveal_strlit("native-impact-v1");
        reveal_strlit("cost-inputs-v1");
        reveal_strlit("next");
        assert("native-impact-v1"@[0] == 'n');
        assert("native-impact-v1"@.len() != "next"@.len());
        assert("native-impact-v1"@[0] != "evaluate-data-v1"@[0]);
        assert("cost-data-v1"@.len() != "--version"@.len());
        assert("evaluate-data-v1"@.len() != "--version"@.len());
        assert("evaluate-data-v1"@.len() != "cost-data-v1"@.len());
        assert("impact-summary"@.len() != "--version"@.len());
        assert("impact-summary"@.len() != "cost-data-v1"@.len());
        assert("impact-summary"@.len() != "evaluate-data-v1"@.len());
        assert("endpoint-tests"@.len() != "--version"@.len());
        assert("endpoint-tests"@.len() != "cost-data-v1"@.len());
        assert("endpoint-tests"@.len() != "evaluate-data-v1"@.len());
        assert("endpoint-tests"@[0] != "impact-summary"@[0]);
        assert("closure-v1"@.len() != "--version"@.len());
        assert("closure-v1"@.len() != "cost-data-v1"@.len());
        assert("closure-v1"@.len() != "evaluate-data-v1"@.len());
        assert("closure-v1"@.len() != "impact-summary"@.len());
        assert("closure-v1"@.len() != "endpoint-tests"@.len());
        assert("collection-tests-v1"@.len() != "--version"@.len());
        assert("collection-tests-v1"@.len() != "cost-data-v1"@.len());
        assert("collection-tests-v1"@.len() != "evaluate-data-v1"@.len());
        assert("collection-tests-v1"@.len() != "impact-summary"@.len());
        assert("collection-tests-v1"@.len() != "endpoint-tests"@.len());
        assert("collection-tests-v1"@.len() != "closure-v1"@.len());
        assert("cost-inputs-v1"@.len() != "--version"@.len());
        assert("cost-inputs-v1"@.len() != "cost-data-v1"@.len());
        assert("cost-inputs-v1"@.len() != "evaluate-data-v1"@.len());
        assert("cost-inputs-v1"@[0] != "impact-summary"@[0]);
        assert("cost-inputs-v1"@[0] != "endpoint-tests"@[0]);
        assert("cost-inputs-v1"@.len() != "closure-v1"@.len());
        assert("cost-inputs-v1"@.len() != "collection-tests-v1"@.len());
        assert("next"@.len() != "--version"@.len());
        assert("next"@.len() != "cost-data-v1"@.len());
        assert("next"@.len() != "evaluate-data-v1"@.len());
        assert("next"@.len() != "impact-summary"@.len());
        assert("next"@.len() != "endpoint-tests"@.len());
        assert("next"@.len() != "closure-v1"@.len());
        assert("next"@.len() != "collection-tests-v1"@.len());
        assert("next"@.len() != "cost-inputs-v1"@.len());
    }
    if !matches!(operation(Some("--version"),1),Operation::Version) { panic!(); }
    if !matches!(operation(Some("cost-data-v1"),1),Operation::CostData) { panic!(); }
    if !matches!(operation(Some("evaluate-data-v1"),1),Operation::Evaluate) { panic!(); }
    if !matches!(operation(Some("impact-summary"),1),Operation::Summary) { panic!(); }
    if !matches!(operation(Some("endpoint-tests"),1),Operation::Endpoint) { panic!(); }
    if !matches!(operation(Some("closure-v1"),1),Operation::Closure) { panic!(); }
    if !matches!(operation(Some("collection-tests-v1"),1),Operation::Collection) { panic!(); }
    if !matches!(operation(Some("native-impact-v1"),1),Operation::NativeImpact) { panic!(); }
    if !matches!(operation(Some("cost-inputs-v1"),1),Operation::Prepare) { panic!(); }
    if !matches!(operation(None,1),Operation::Judge)
       || !matches!(operation(Some("--version"),2),Operation::Judge)
       || !matches!(operation(Some("next"),1),Operation::Judge) { panic!(); }
}

fn expect(actual: bool)
    requires actual,
{
    if !actual { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_uses_exact_declarations_and_keeps_matching_rows() {
    use policy::{declares_name, matches_declaration, matching_targets, plan_has_claim};
    proof {
        reveal_strlit("cost");
        reveal_strlit("costly");
        assert("cost"@.len() != "costly"@.len());
    }
    let rows = [(2u8, Some("cost")), (7u8, None), (9u8, Some("costly")), (3u8, Some("cost"))];
    let targets = matching_targets(&rows, "cost");
    proof {
        let values = seq![(2u8, Some("cost")), (7u8, None), (9u8, Some("costly")), (3u8, Some("cost"))];
        let matched = |row: (u8, Option<&str>)| row.1 matches Some(value) && value@ == "cost"@;
        assert(rows@ =~= values);
        values.take(0).lemma_filter_push(values[0], matched);
        values.take(1).lemma_filter_push(values[1], matched);
        values.take(2).lemma_filter_push(values[2], matched);
        values.take(3).lemma_filter_push(values[3], matched);
        assert(values =~= values.take(3).push(values[3]));
        assert(values.take(3) =~= values.take(2).push(values[2]));
        assert(values.take(2) =~= values.take(1).push(values[1]));
        assert(values.take(1) =~= values.take(0).push(values[0]));
        assert(values.filter(matched) =~= seq![values[0], values[3]]);
    }
    expect(targets.len() == 2);
    expect(targets[0] == 2 && targets[1] == 3);
    expect(!matches_declaration(None, "cost"));
    expect(declares_name(&["cost"], "cost"));
    expect(!declares_name(&[], "cost"));
    expect(plan_has_claim(&["costly", "cost"], &["cost"]));
    expect(!plan_has_claim(&["cost"], &[]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn impact_evidence_rejects_wrong_endpoints_scope_and_missing_view() {
    use policy::{admit_tree, collection_request_matches, reply_commits_match, required_registration_view};
    proof {
        reveal_strlit("base");
        reveal_strlit("candidate");
        reveal_strlit("collect");
        reveal_strlit("execute-unit");
        assert("base"@.len() != "candidate"@.len());
        assert("collect"@.len() != "execute-unit"@.len());
    }
    expect(matches!(admit_tree("base", "base"), Ok(())));
    expect(matches!(admit_tree("base", "candidate"), Err(_)));
    expect(reply_commits_match(["base", "candidate"], Some(("base", "candidate"))));
    expect(!reply_commits_match(["base", "candidate"], Some(("candidate", "base"))));
    expect(!reply_commits_match(["base", "candidate"], Some(("base", "base"))));
    expect(!reply_commits_match(["base", "candidate"], None));
    expect(collection_request_matches(true, Some("collect")));
    expect(!collection_request_matches(false, Some("collect")));
    expect(!collection_request_matches(true, Some("execute-unit")));
    expect(!collection_request_matches(true, None));
    expect(matches!(required_registration_view(Some(5u8)), Ok(5)));
    expect(matches!(required_registration_view(None::<u8>), Err(_)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn evaluation_keeps_observation_then_close_then_business() {
    use policy::finish_evaluation;
    let refused = finish_evaluation(Err::<u8, u8>(1), Err(2), Err::<u8, u8>(3));
    expect(matches!(refused, (None, Err(1))));
    let close = finish_evaluation(Ok(4u8), Err(2u8), Err::<u8, u8>(3));
    expect(matches!(close, (Some(4), Err(2))));
    let business = finish_evaluation(Ok(4u8), Ok(()), Err::<u8, u8>(3));
    expect(matches!(business, (Some(4), Err(3))));
    let accepted = finish_evaluation(Ok(4u8), Ok::<(), u8>(()), Ok(5u8));
    expect(matches!(accepted, (Some(4), Ok(5))));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn delta_admission_uses_every_field_and_order_and_scheduling_projects_paths() {
    use policy::{admit_delta, scheduling_paths, Delta, equal_text};
    proof {
        reveal_strlit("new");
        reveal_strlit("old-path");
        reveal_strlit("mode");
    }
    let first = Delta { kind:"M".to_owned(), path:"new".to_owned(),
        old_blob: None, new_blob: None, old_mode: None, new_mode: Some("mode".to_owned()) };
    let second = Delta { kind:"M".to_owned(), path:"old-path".to_owned(),
        old_blob: None, new_blob: None, old_mode: None, new_mode: None };
    let expected = vec![first, second];
    expect(matches!(admit_delta(&expected, &expected), Ok(())));
    let empty: [Delta; 0] = [];
    proof {
        let rows = expected@.map_values(|row: Delta| row.evidence());
        let none = empty@.map_values(|row: Delta| row.evidence());
        assert(rows.len() == 2);
        assert(none.len() == 0);
        assert(rows != none);
    }
    expect(matches!(admit_delta(&expected, &empty), Err(_)));
    let reordered = vec![
        Delta { kind:"M".to_owned(), path:"old-path".to_owned(),
            old_blob: None, new_blob: None, old_mode: None, new_mode: None },
        Delta { kind:"M".to_owned(), path:"new".to_owned(),
            old_blob: None, new_blob: None, old_mode: None, new_mode: Some("mode".to_owned()) },
    ];
    proof {
        let rows = expected@.map_values(|row: Delta| row.evidence());
        let swapped = reordered@.map_values(|row: Delta| row.evidence());
        assert("new"@.len() != "old-path"@.len());
        assert(rows[0].1 != swapped[0].1);
        assert(rows != swapped);
    }
    expect(matches!(admit_delta(&expected, &reordered), Err(_)));
    let wrong_mode = vec![
        Delta { kind:"M".to_owned(), path:"new".to_owned(),
            old_blob: None, new_blob: None, old_mode: None, new_mode: None },
        Delta { kind:"M".to_owned(), path:"old-path".to_owned(),
            old_blob: None, new_blob: None, old_mode: None, new_mode: None },
    ];
    proof {
        let rows = expected@.map_values(|row: Delta| row.evidence());
        let changed = wrong_mode@.map_values(|row: Delta| row.evidence());
        assert(rows[0].5 != changed[0].5);
        assert(rows != changed);
    }
    expect(matches!(admit_delta(&expected, &wrong_mode), Err(_)));
    expect(matches!(scheduling_paths(false, &expected), None));
    if let Some(paths) = scheduling_paths(true, &expected) {
        expect(paths.len() == 2);
        proof {
            let keys = paths@.map_values(|path: &str| path@);
            assert(keys[0] == "new"@ && keys[1] == "old-path"@);
        }
        expect(equal_text(paths[0], "new"));
        expect(equal_text(paths[1], "old-path"));
    } else {
        expect(false);
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn response_lengths_accept_exact_partition_only() {
    expect(policy::view_fits(256, 256, 0));
    expect(!policy::view_fits(257, 256, 0));
    expect(!policy::view_fits(256, 256, 1));
    expect(policy::complete_frame(0, 0, 0));
    expect(policy::complete_frame(2, 5, 7));
    expect(!policy::complete_frame(5, 3, 7));
    expect(!policy::complete_frame(2, 4, 7));
    expect(!policy::complete_frame(usize::MAX, 1, 0));
    expect(policy::complete_frame(usize::MAX, 0, usize::MAX));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn findings_choose_original_side_then_exact_record() {
    use policy::finding_origin::*;
    expect(matches!(record_source(Some((10u8,2)),Some((20u8,3)),true), Some((20u8,3u8))));
    expect(matches!(record_source(Some((10u8,2)),Some((20u8,2)),true), Some((10u8,2u8))));
    expect(matches!(record_source(Some((10u8,2)),Some((20u8,2)),false), Some((20u8,2u8))));
    expect(matches!(record_source(Some((10u8,1)),None,false), Some((10u8,1u8))));
    let root = root_pointer("root", "root", false, "/files/4");
    let fragment = root_pointer("root", "fragment", false, "/files/4");
    let converted = root_pointer("root", "root", true, "/files/4");
    proof {
        reveal_strlit("root"); reveal_strlit("fragment");
        assert("root"@.len() != "fragment"@.len());
        assert("root"@ != "fragment"@);
    }
    expect(policy::compare_bytes(root.as_bytes(), "/files/4".as_bytes()) == 0);
    expect(policy::equal_text(fragment, ""));
    expect(policy::equal_text(converted, ""));
    let delta = record_reference(3, "file", "base", "/0");
    let old = record_reference(2, "file", "base", "/0");
    let current = workflow_reference("candidate", "/2", Some(2), 2);
    let migrated = workflow_reference("base", "/2", Some(2), 1);
    proof {
        reveal_strlit("file"); reveal_strlit("base"); reveal_strlit("candidate");
        reveal_strlit("/registries/"); reveal_strlit("/workflow"); reveal_strlit("/0");
        reveal_strlit("/2"); reveal_strlit(""); reveal_strlit("/registries/base/0");
        reveal_strlit("/registries/candidate/workflow/2"); reveal_strlit("/registries/base/workflow");
        assert(old@ =~= "/registries/base/0"@);
        assert(current@ =~= "/registries/candidate/workflow/2"@);
        assert(migrated@ =~= "/registries/base/workflow"@);
    }
    expect(policy::compare_bytes(delta.as_str().as_bytes(),"file".as_bytes()) == 0);
    expect(policy::compare_bytes(old.as_str().as_bytes(),"/registries/base/0".as_bytes()) == 0);
    expect(policy::compare_bytes(current.as_str().as_bytes(),"/registries/candidate/workflow/2".as_bytes()) == 0);
    expect(policy::compare_bytes(migrated.as_str().as_bytes(),"/registries/base/workflow".as_bytes()) == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn findings_distinguish_repaired_history_and_report_the_actual_witness() {
    use policy::finding_origin::*;
    expect(matches!(ambiguity(2,true,true,Some(5u8)), Ambiguity::Historical));
    expect(matches!(ambiguity(2,false,true,Some(5u8)), Ambiguity::Reached(5)));
    expect(matches!(ambiguity::<u8>(2,false,false,None), Ambiguity::Historical));
    expect(matches!(ambiguity(1,false,false,Some(5u8)), Ambiguity::Unique));
    expect(matches!(reached_edge(Some(2u8),Some(5u8)), Some((2u8,true))));
    expect(matches!(reached_edge(None,Some(5u8)), Some((5u8,false))));
    expect(reached_edge::<u8>(None,None).is_none());
    expect(matches!(problem(false,false,false),Some(EdgeProblem::MissingSource)));
    expect(matches!(problem(true,false,false),Some(EdgeProblem::MissingTarget)));
    expect(matches!(problem(true,true,false),Some(EdgeProblem::InvalidType)));
    expect(problem(true,true,true).is_none());
    let start = "seed".to_owned(); let end = "target".to_owned();
    let steps = [edge("seed",policy::EdgeKind::Compile,"middle"), edge("middle",policy::EdgeKind::Compile,"last")];
    let chain = witness(&start, &steps, Some(&end)); let inner = witness(&start,&steps,None);
    expect(chain.len() == 4 && inner.len() == 3);
    expect(policy::compare_bytes(chain[0].as_str().as_bytes(),"seed".as_bytes()) == 0);
    expect(policy::compare_bytes(chain[1].as_str().as_bytes(),"middle".as_bytes()) == 0);
    expect(policy::compare_bytes(chain[2].as_str().as_bytes(),"last".as_bytes()) == 0);
    expect(policy::compare_bytes(chain[3].as_str().as_bytes(),"target".as_bytes()) == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn classifier_prefix_and_registry_relocation_keep_exact_results() {
    use policy::{classification_code, register_path_change};
    proof {
        reveal_strlit("E_"); vstd::string::is_ascii_spec_bytes("E_");
        assert("E_".spec_bytes()[0] == 69 && "E_".spec_bytes()[1] == 95);
        reveal_strlit("E_DETAIL"); reveal_strlit("xE_"); reveal_strlit("E");
        reveal_strlit("one"); reveal_strlit("two");
        assert("one"@[0] != "two"@[0]);
        assert("one"@ != "two"@);
        vstd::string::is_ascii_spec_bytes("E_DETAIL");
        vstd::string::is_ascii_spec_bytes("xE_");
        vstd::string::is_ascii_spec_bytes("E");
        assert("E_DETAIL".spec_bytes().len() == 8);
        assert("E_DETAIL".spec_bytes()[0] == 69 && "E_DETAIL".spec_bytes()[1] == 95);
        assert("xE_".spec_bytes().len() == 3 && "xE_".spec_bytes()[0] == 120);
        assert("E".spec_bytes().len() == 1);
    }
    let coded = classification_code("E_DETAIL");
    let later = classification_code("xE_");
    let short = classification_code("E");
    assert(coded@ == "E_DETAIL"@);
    assert(later@ == "E_WORKFLOW_INPUT"@);
    assert(short@ == "E_WORKFLOW_INPUT"@);
    let mut fields = Vec::new();
    let same = register_path_change(&mut fields, Some("one"), Some("one")); expect(!same);
    let missing = register_path_change(&mut fields, None, Some("two")); expect(!missing);
    let removed = register_path_change(&mut fields, Some("one"), None); expect(!removed);
    let moved = register_path_change(&mut fields, Some("one"), Some("two")); expect(moved);
    let length = fields.len(); expect(length == 1);
    assert(fields@[0]@ == "/$registry_path"@);
    let existing = register_path_change(&mut fields, Some("two"), Some("two")); expect(existing);
    let retained = fields.len(); expect(retained == 1);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn ordered_registration_arrays_preserve_only_exact_sequence_fields() {
    use policy::ordered_array_field;
    proof {
        reveal_strlit("argv"); reveal_strlit("version_argv"); reveal_strlit("operations");
        reveal_strlit("priority"); reveal_strlit(""); reveal_strlit("Priority");
        reveal_strlit("argv/"); reveal_strlit("resources");
        assert("argv"@.len() == 4 && "version_argv"@.len() == 12 &&
            "operations"@.len() == 10 && "priority"@.len() == 8);
        assert(""@.len() == 0 && "argv/"@.len() == 5 && "resources"@.len() == 9);
        assert("Priority"@.len() == 8 && "Priority"@[0] != "priority"@[0]);
    }
    expect(ordered_array_field("argv"));
    expect(ordered_array_field("version_argv"));
    expect(ordered_array_field("operations"));
    expect(ordered_array_field("priority"));
    expect(!ordered_array_field(""));
    expect(!ordered_array_field("Priority"));
    expect(!ordered_array_field("argv/"));
    expect(!ordered_array_field("resources"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registration_child_path_observation_controls_fallback_and_removal() {
    use policy::registration_environment::effective_child_path;
    let inherited = effective_child_path(Some(11u8), None);
    expect(inherited == Some(11u8));
    let replaced = effective_child_path(Some(11u8), Some(Some(22u8)));
    expect(replaced == Some(22u8));
    let removed = effective_child_path(Some(11u8), Some(None));
    expect(removed.is_none());
    let unavailable = effective_child_path::<u8>(None, None);
    expect(unavailable.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn workflow_selection_keeps_the_exact_endpoint_and_delta_paths() {
    use policy::workflow_paths::*;
    let delta = schema_paths(2usize, 5usize, 1, 2);
    let same = schema_paths(2usize, 5usize, 1, 1);
    let same_empty = same.is_empty(); expect(same_empty);
    let accepted = admit_rules(&delta, &[2,5,2]); expect(accepted);
    let denied = admit_rules(&delta, &[5,7]); expect(!denied);
    let migration = migration_applies(1,2,Some(1),Some(2),true); expect(migration);
    let wrong = migration_applies(1,2,Some(2),Some(1),true); expect(!wrong);
    let absent = migration_applies(1,2,None,Some(2),true); expect(!absent);
    let no_test = migration_applies(1,2,Some(1),Some(2),false); expect(!no_test);
    let stable = stability_paths(&delta, &[2,7,2], 9, false);
    let changed = stability_paths(&delta, &[2,7,2], 9, true);
    assert(stable@ =~= set![2usize]);
    let only_match = stable.contains(&2usize); expect(only_match);
    let registry_missing = stable.contains(&9usize); expect(!registry_missing);
    let registry_included = changed.contains(&9usize); expect(registry_included);
    let mut paths = same;
    let disabled = integration_required(&mut paths,false,false,&[2,5]); expect(!disabled);
    let base_rules = [5usize, 5usize];
    assert(base_rules@.to_set() =~= set![5usize]);
    let from_base = integration_required(&mut paths,true,false,&base_rules);
    assert(paths@.contains(5usize)); expect(from_base);
    let candidate_rules = [2usize];
    assert(candidate_rules@.to_set() =~= set![2usize]);
    let from_candidate = integration_required(&mut paths,false,true,&candidate_rules);
    assert(paths@.contains(2usize)); expect(from_candidate);
    let first = paths.contains(&5usize); expect(first);
    let second = paths.contains(&2usize); expect(second);
    assert(paths@ =~= set![2usize, 5usize]);
}

pub struct WorkflowRow(pub u8);

impl policy::RequirementEdges for WorkflowRow {
    #[cfg(verus_keep_ghost)]
    open spec fn contains(&self, edge: &Self) -> bool { self.0 == edge.0 }

    fn contains_edge(&self, edge: &Self) -> (found: bool) {
        self.0 == edge.0
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn edge_diagnostics_prefer_files_then_the_first_matching_workflow_row() {
    use policy::{EdgeReference, RequirementEdges, edge_reference};
    let rows = [WorkflowRow(1), WorkflowRow(2), WorkflowRow(2)];
    let edge = WorkflowRow(2);
    let file = edge_reference(Some(11u8), &rows, &edge);
    expect(matches!(file, EdgeReference::File(11)));
    let workflow = edge_reference(None::<u8>, &rows, &edge);
    if let EdgeReference::Workflow(i) = workflow {
        assert(rows@[i as int].0 == 2);
        assert(rows@[1].0 == 2);
        assert(i != 0);
        assert(i <= 1);
        expect(i == 1);
    } else {
        assert(rows@[1].contains(&edge));
        assert(false);
        panic!();
    }
    let project = edge_reference(None::<u8>, &rows, &WorkflowRow(3));
    if let EdgeReference::Workflow(i) = project {
        assert(rows@[i as int].0 == 3);
        if i == 0 {} else if i == 1 {} else { assert(i == 2); }
        assert(false);
    }
    expect(matches!(project, EdgeReference::Project));
}

pub struct RecordRows(pub String);
pub struct NodeId;

impl policy::RecordTargets for RecordRows {
    #[cfg(verus_keep_ghost)]
    open spec fn targets(&self) -> Seq<String> { seq![self.0] }

    fn target_rows(&self) -> (out: Vec<&String>) {
        let mut out = Vec::new();
        out.push(&self.0);
        assert(out@.map_values(|row: &String| *row) =~= seq![self.0]);
        out
    }
}

impl policy::SeedEncoder for NodeId {
    #[cfg(verus_keep_ghost)]
    open spec fn encoded(&self, _reference: Seq<char>, _reason: Seq<char>, node: Seq<char>) -> Seq<char> { node }

    fn encode(&self, fields: [&str; 3]) -> (out: String) {
        fields[2].to_owned()
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn changed_records_seed_old_and_new_consumers_but_unchanged_records_seed_neither() {
    let base = RecordRows("old".to_owned());
    let candidate = RecordRows("new".to_owned());
    let mut seeds = std::collections::BTreeSet::new();
    let mut fields = Vec::new();
    let unchanged = policy::register_record_change(
        &mut fields, &mut seeds, &NodeId, "/record", Some(("before", &base)), Some(("before", &candidate)),
    );
    expect(!unchanged);
    proof {
        assert(seeds@.map(|row: policy::Seed| policy::seed_fields(row)) =~= Set::<policy::SeedFields>::empty());
        if !seeds@.is_empty() {
            let row = choose|row: policy::Seed| seeds@.contains(row);
            assert(seeds@.map(|row: policy::Seed| policy::seed_fields(row)).contains(policy::seed_fields(row)));
        }
        assert(seeds@.is_empty());
    }
    let empty = seeds.is_empty(); expect(empty);
    proof {
        reveal_strlit("before"); reveal_strlit("after");
        assert("before"@.len() != "after"@.len());
        assert("before"@ != "after"@);
    }
    let changed = policy::register_record_change(
        &mut fields, &mut seeds, &NodeId, "/record", Some(("before", &base)), Some(("after", &candidate)),
    );
    expect(changed);
    let count = fields.len(); expect(count == 1);
    let old = seed("old", "old", "/record", "record-change");
    let new = seed("new", "new", "/record", "record-change");
    proof {
        use policy::RecordTargets;
        let a = policy::record_seed_fields(&NodeId, "/record"@, base.targets());
        let b = policy::record_seed_fields(&NodeId, "/record"@, candidate.targets());
        assert(base.targets().map_values(|target: String| policy::encoded_fields(
            &NodeId, target@, "/record"@, "record-change"@)) =~= seq![policy::seed_fields(old)]);
        assert(candidate.targets().map_values(|target: String| policy::encoded_fields(
            &NodeId, target@, "/record"@, "record-change"@)) =~= seq![policy::seed_fields(new)]);
        let empty = Seq::<policy::SeedFields>::empty();
        assert(empty.to_set() =~= Set::<policy::SeedFields>::empty());
        empty.lemma_push_to_set_commute(policy::seed_fields(old));
        empty.lemma_push_to_set_commute(policy::seed_fields(new));
        assert(empty.push(policy::seed_fields(old)) =~= seq![policy::seed_fields(old)]);
        assert(empty.push(policy::seed_fields(new)) =~= seq![policy::seed_fields(new)]);
        assert(a =~= set![policy::seed_fields(old)]);
        assert(b =~= set![policy::seed_fields(new)]);
        let actual = seeds@.map(|row: policy::Seed| policy::seed_fields(row));
        assert(actual.contains(policy::seed_fields(old)));
        assert(actual.contains(policy::seed_fields(new)));
        let a = choose|row: policy::Seed| seeds@.contains(row) && policy::seed_fields(row) == policy::seed_fields(old);
        let b = choose|row: policy::Seed| seeds@.contains(row) && policy::seed_fields(row) == policy::seed_fields(new);
        assert(a.same(&old) && b.same(&new));
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn canonical_operations_consume_only_registered_runtime_resources() {
    use policy::EdgeKind::*;
    expect(policy::valid_node_roles(RuntimeInput, Resource, Operation));
    expect(!policy::valid_node_roles(RuntimeInput, Operation, Resource));
    expect(!policy::valid_node_roles(RuntimeInput, File, Operation));
    expect(!policy::valid_node_roles(RuntimeInput, Project, Operation));
    expect(!policy::valid_node_roles(RuntimeInput, Operation, Operation));
    expect(!policy::valid_node_roles(Compile, Resource, Operation));
    expect(!policy::valid_node_roles(BuildInput, Resource, Operation));
    expect(!policy::valid_node_roles(TestExecution, Operation, Test));
    expect(!policy::valid_node_roles(JudgeTrigger, Resource, Operation));
}

/// Bits name File, Project, Script, Input, Test, Judge, Tool and Environment.
fn check_type_row(kind: policy::EdgeKind, from: policy::EndpointRole, mask: u8)
    requires
        policy::permitted_types(kind, from, File) == (mask & 1u8 != 0),
        policy::permitted_types(kind, from, Project) == (mask & 2u8 != 0),
        policy::permitted_types(kind, from, Script) == (mask & 4u8 != 0),
        policy::permitted_types(kind, from, Resource) == (mask & 8u8 != 0),
        policy::permitted_types(kind, from, Test) == (mask & 16u8 != 0),
        policy::permitted_types(kind, from, Judge) == (mask & 32u8 != 0),
        policy::permitted_types(kind, from, Resource) == (mask & 64u8 != 0),
        policy::permitted_types(kind, from, Resource) == (mask & 128u8 != 0),
{
    let file = policy::valid_node_roles(kind, from, File);
    let project = policy::valid_node_roles(kind, from, Project);
    let script = policy::valid_node_roles(kind, from, Script);
    let input = policy::valid_node_roles(kind, from, Resource);
    let test = policy::valid_node_roles(kind, from, Test);
    let judge = policy::valid_node_roles(kind, from, Judge);
    let tool = policy::valid_node_roles(kind, from, Resource);
    let environment = policy::valid_node_roles(kind, from, Resource);
    expect(file == (mask & 1u8 != 0));
    expect(project == (mask & 2u8 != 0));
    expect(script == (mask & 4u8 != 0));
    expect(input == (mask & 8u8 != 0));
    expect(test == (mask & 16u8 != 0));
    expect(judge == (mask & 32u8 != 0));
    expect(tool == (mask & 64u8 != 0));
    expect(environment == (mask & 128u8 != 0));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn all_320_edge_type_combinations_match_the_independent_table() {
    use policy::EdgeKind::*;
    proof {
        assert((0u8 & 1u8) == 0u8 && (0u8 & 2u8) == 0u8 && (0u8 & 4u8) == 0u8 && (0u8 & 8u8) == 0u8
            && (0u8 & 16u8) == 0u8 && (0u8 & 32u8) == 0u8 && (0u8 & 64u8) == 0u8 && (0u8 & 128u8) == 0u8) by(bit_vector);
        assert((2u8 & 1u8) == 0u8 && (2u8 & 2u8) == 2u8 && (2u8 & 4u8) == 0u8 && (2u8 & 8u8) == 0u8
            && (2u8 & 16u8) == 0u8 && (2u8 & 32u8) == 0u8 && (2u8 & 64u8) == 0u8 && (2u8 & 128u8) == 0u8) by(bit_vector);
        assert((6u8 & 1u8) == 0u8 && (6u8 & 2u8) == 2u8 && (6u8 & 4u8) == 4u8 && (6u8 & 8u8) == 0u8
            && (6u8 & 16u8) == 0u8 && (6u8 & 32u8) == 0u8 && (6u8 & 64u8) == 0u8 && (6u8 & 128u8) == 0u8) by(bit_vector);
        assert((16u8 & 1u8) == 0u8 && (16u8 & 2u8) == 0u8 && (16u8 & 4u8) == 0u8 && (16u8 & 8u8) == 0u8
            && (16u8 & 16u8) == 16u8 && (16u8 & 32u8) == 0u8 && (16u8 & 64u8) == 0u8 && (16u8 & 128u8) == 0u8) by(bit_vector);
        assert((32u8 & 1u8) == 0u8 && (32u8 & 2u8) == 0u8 && (32u8 & 4u8) == 0u8 && (32u8 & 8u8) == 0u8
            && (32u8 & 16u8) == 0u8 && (32u8 & 32u8) == 32u8 && (32u8 & 64u8) == 0u8 && (32u8 & 128u8) == 0u8) by(bit_vector);
        assert((38u8 & 1u8) == 0u8 && (38u8 & 2u8) == 2u8 && (38u8 & 4u8) == 4u8 && (38u8 & 8u8) == 0u8
            && (38u8 & 16u8) == 0u8 && (38u8 & 32u8) == 32u8 && (38u8 & 64u8) == 0u8 && (38u8 & 128u8) == 0u8) by(bit_vector);
        assert((39u8 & 1u8) == 1u8 && (39u8 & 2u8) == 2u8 && (39u8 & 4u8) == 4u8 && (39u8 & 8u8) == 0u8
            && (39u8 & 16u8) == 0u8 && (39u8 & 32u8) == 32u8 && (39u8 & 64u8) == 0u8 && (39u8 & 128u8) == 0u8) by(bit_vector);
    }
    check_type_row(Compile, File, 2);
    check_type_row(Compile, Project, 2);
    check_type_row(Compile, Script, 0);
    check_type_row(Compile, Resource, 0);
    check_type_row(Compile, Test, 0);
    check_type_row(Compile, Judge, 0);
    check_type_row(Compile, Resource, 0);
    check_type_row(Compile, Resource, 0);
    check_type_row(BuildInput, File, 6);
    check_type_row(BuildInput, Project, 6);
    check_type_row(BuildInput, Script, 6);
    check_type_row(BuildInput, Resource, 6);
    check_type_row(BuildInput, Test, 0);
    check_type_row(BuildInput, Judge, 0);
    check_type_row(BuildInput, Resource, 6);
    check_type_row(BuildInput, Resource, 6);
    check_type_row(RuntimeInput, File, 39);
    check_type_row(RuntimeInput, Project, 38);
    check_type_row(RuntimeInput, Script, 38);
    check_type_row(RuntimeInput, Resource, 38);
    check_type_row(RuntimeInput, Test, 0);
    check_type_row(RuntimeInput, Judge, 0);
    check_type_row(RuntimeInput, Resource, 38);
    check_type_row(RuntimeInput, Resource, 38);
    check_type_row(TestExecution, File, 16);
    check_type_row(TestExecution, Project, 16);
    check_type_row(TestExecution, Script, 16);
    check_type_row(TestExecution, Resource, 16);
    check_type_row(TestExecution, Test, 0);
    check_type_row(TestExecution, Judge, 0);
    check_type_row(TestExecution, Resource, 16);
    check_type_row(TestExecution, Resource, 16);
    check_type_row(JudgeTrigger, File, 32);
    check_type_row(JudgeTrigger, Project, 32);
    check_type_row(JudgeTrigger, Script, 0);
    check_type_row(JudgeTrigger, Resource, 32);
    check_type_row(JudgeTrigger, Test, 0);
    check_type_row(JudgeTrigger, Judge, 0);
    check_type_row(JudgeTrigger, Resource, 32);
    check_type_row(JudgeTrigger, Resource, 32);
}

fn edge(from: &str, kind: policy::EdgeKind, to: &str) -> (out: policy::Edge)
    ensures out.from_bytes() == from.spec_bytes(), out.kind == kind,
        out.to_bytes() == to.spec_bytes(), out.from@ == from@, out.to@ == to@,
{
    policy::Edge { from: from.to_owned(), kind, to: to.to_owned() }
}

fn edge_before(a: &policy::Edge, b: &policy::Edge)
    requires a.less(b), !a.same(b),
{
    use core::cmp::Ordering;
    proof { policy::edge_order_laws(a, b, b); }
    let forward = a.cmp(b);
    let reverse = b.cmp(a);
    let partial = a.partial_cmp(b);
    let equal = a == b;
    assert(forward == Ordering::Less);
    assert(reverse == Ordering::Greater);
    assert(partial == Some(Ordering::Less));
    assert(!equal);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn typed_union_preserves_empty_and_single_endpoint_boundaries() {
    use std::collections::BTreeSet;
    proof {
        policy::edge_obeys_cmp();
        broadcast use vstd::set::Set::lemma_set_map_insert_commute;
    }
    let empty: BTreeSet<policy::Edge> = BTreeSet::new();
    proof {
        assert(empty@.map(|e: policy::Edge| e.key()) =~= Set::<policy::EdgeKey>::empty());
        assert((empty@.map(|e: policy::Edge| e.key()) + empty@.map(|e: policy::Edge| e.key())) =~= Set::<policy::EdgeKey>::empty());
    }
    let out = policy::union(&empty, &empty);
    assert(out.len() == 0);
    let item = edge("根\0", policy::EdgeKind::JudgeTrigger, "");
    let same_bytes = edge("根\0", policy::EdgeKind::JudgeTrigger, "");
    let mut base = BTreeSet::new();
    base.insert(item.clone());
    base.insert(item.clone());
    assert(base@ == Set::<policy::Edge>::empty().insert(item));
    let mut candidate = BTreeSet::new();
    candidate.insert(same_bytes.clone());
    assert(candidate@ == Set::<policy::Edge>::empty().insert(same_bytes));
    proof {
        assert(base@.map(|e: policy::Edge| e.key()) =~= Set::<policy::EdgeKey>::empty().insert(item.key()));
        assert(candidate@.map(|e: policy::Edge| e.key()) =~= Set::<policy::EdgeKey>::empty().insert(item.key()));
        assert((base@.map(|e: policy::Edge| e.key()) + empty@.map(|e: policy::Edge| e.key())) =~= Set::<policy::EdgeKey>::empty().insert(item.key()));
        assert((empty@.map(|e: policy::Edge| e.key()) + candidate@.map(|e: policy::Edge| e.key())) =~= Set::<policy::EdgeKey>::empty().insert(item.key()));
        assert((base@.map(|e: policy::Edge| e.key()) + candidate@.map(|e: policy::Edge| e.key())) =~= Set::<policy::EdgeKey>::empty().insert(item.key()));
        assert(Set::<policy::EdgeKey>::empty().insert(item.key()).len() == 1);
    }
    let out = policy::union(&base, &empty);
    assert(out.len() == 1);
    assert(policy::union_edge_keys(out@).to_set().contains(out@[0].edge.key()));
    assert(out[0].edge.key() == item.key());
    assert(out[0].origin == policy::Origin::Base);
    expect(policy::changed_edge(&out[0]).is_some());
    let out = policy::union(&empty, &candidate);
    assert(out.len() == 1);
    assert(policy::union_edge_keys(out@).to_set().contains(out@[0].edge.key()));
    assert(out[0].edge.key() == item.key());
    assert(out[0].origin == policy::Origin::Candidate);
    expect(policy::changed_edge(&out[0]).is_some());
    let out = policy::union(&base, &candidate);
    assert(out.len() == 1);
    assert(policy::union_edge_keys(out@).to_set().contains(out@[0].edge.key()));
    assert(out[0].edge.key() == item.key());
    assert(out[0].origin == policy::Origin::Both);
    expect(policy::changed_edge(&out[0]).is_none());
    let cloned = out[0].clone();
    assert(cloned.edge.key() == item.key() && cloned.origin == policy::Origin::Both);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn typed_union_has_exact_sorted_slots_and_all_three_origins() {
    use std::collections::BTreeSet;
    use policy::EdgeKind::*;
    proof {
        policy::edge_obeys_cmp();
        broadcast use vstd::set::Set::lemma_set_map_insert_commute;
    }
    let first = edge("", Compile, "根\0");
    let shared = edge("", BuildInput, "根\0");
    let last = edge("", RuntimeInput, "根\0");
    let mut base = BTreeSet::new();
    base.insert(shared.clone());
    base.insert(first.clone());
    assert(base@ == Set::<policy::Edge>::empty().insert(shared).insert(first));
    let mut candidate = BTreeSet::new();
    candidate.insert(last.clone());
    candidate.insert(shared.clone());
    candidate.insert(last.clone());
    assert(candidate@ == Set::<policy::Edge>::empty().insert(last).insert(shared));
    proof {
        assert(base@.map(|e: policy::Edge| e.key()) =~= Set::<policy::EdgeKey>::empty().insert(first.key()).insert(shared.key()));
        assert(candidate@.map(|e: policy::Edge| e.key()) =~= Set::<policy::EdgeKey>::empty().insert(shared.key()).insert(last.key()));
        assert((base@.map(|e: policy::Edge| e.key()) + candidate@.map(|e: policy::Edge| e.key()))
            =~= Set::<policy::EdgeKey>::empty().insert(first.key()).insert(shared.key()).insert(last.key()));
        assert(Set::<policy::EdgeKey>::empty().insert(first.key()).insert(shared.key()).insert(last.key()).len() == 3);
    }
    let out = policy::union(&base, &candidate);
    assert(out.len() == 3);
    proof {
        reveal(policy::ordered_union);
        assert forall|i: int| 0 <= i < out.len() implies
            (#[trigger] out@[i]).edge.key() == first.key()
                || out@[i].edge.key() == shared.key() || out@[i].edge.key() == last.key() by {
            assert(policy::union_edge_keys(out@).to_set().contains(out@[i].edge.key()));
        }
        policy::edge_order_laws(&out@[0].edge, &out@[1].edge, &out@[2].edge);
        policy::edge_order_laws(&out@[1].edge, &out@[2].edge, &out@[2].edge);
        assert(out@[0].edge.kind.rank_spec() < out@[1].edge.kind.rank_spec());
        assert(out@[1].edge.kind.rank_spec() < out@[2].edge.kind.rank_spec());
    }
    assert(out[0].edge.key() == first.key());
    assert(out[1].edge.key() == shared.key());
    assert(out[2].edge.key() == last.key());
    assert(out[0].origin == policy::Origin::Base);
    assert(out[1].origin == policy::Origin::Both);
    assert(out[2].origin == policy::Origin::Candidate);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn typed_edge_indices_preserve_parallel_slots_cycles_and_duplicate_roots() {
    broadcast use {policy::name_members_membership};
    use policy::EdgeKind::*;
    proof { abc_byte_order(); }
    let names: Vec<&str> = vec!["a", "b", "c"];
    proof {
        assert forall|i: int, j: int| 0 <= i < j < names.len()
            implies policy::byte_lt(#[trigger] names@[i].spec_bytes(), #[trigger] names@[j].spec_bytes()) by {
            assert(policy::byte_prefix(names@[i].spec_bytes(), names@[j].spec_bytes(), 0));
        }
    }
    let direct = edge("a", Compile, "c");
    let parallel_first = edge("a", TestExecution, "b");
    let parallel_next = edge("a", RuntimeInput, "b");
    let onward = edge("b", Compile, "c");
    let cycle = edge("c", JudgeTrigger, "a");
    let rows: Vec<Vec<&policy::Edge>> = vec![
        vec![&direct, &parallel_first, &parallel_next], vec![&onward], vec![&cycle],
    ];
    let roots: Vec<&str> = vec!["c", "a", "b", "b"];
    proof {
        assert(policy::name_members(names@).contains("a".spec_bytes()));
        assert(policy::name_members(names@).contains("b".spec_bytes()));
        assert(policy::name_members(names@).contains("c".spec_bytes()));
        assert forall|r: int, s: int| 0 <= r < rows.len() && 0 <= s < rows@[r].len()
            implies policy::name_members(names@).contains(#[trigger] rows@[r]@[s].to_bytes()) by {
            if r == 0 {
                assert(rows@[r]@[s] == &direct || rows@[r]@[s] == &parallel_first
                    || rows@[r]@[s] == &parallel_next);
            } else if r == 1 { assert(rows@[r]@[s] == &onward); }
            else { assert(rows@[r]@[s] == &cycle); }
        }
        assert(policy::edge_names_present(names@, rows@, roots@));
    }
    let result = policy::index_edges(&names, &rows, &roots);
    assert(result.is_some());
    let mapped = result.unwrap();
    assert(mapped.rows.len() == 3);
    assert(mapped.rows[0]@ == seq![2usize, 1, 1]) by {
        assert(policy::edge_indices_match(names@, rows@[0]@, mapped.rows@[0]@));
    }
    assert(mapped.rows[1]@ == seq![2usize]) by {
        assert(policy::edge_indices_match(names@, rows@[1]@, mapped.rows@[1]@));
    }
    assert(mapped.rows[2]@ == seq![0usize]) by {
        assert(policy::edge_indices_match(names@, rows@[2]@, mapped.rows@[2]@));
    }
    assert(mapped.roots@ == seq![2usize, 0, 1, 1]) by {
        assert(policy::name_indices_match(names@, roots@, mapped.roots@));
    }
}

proof fn empty_before_root()
    ensures policy::byte_lt("".spec_bytes(), "根".spec_bytes()),
{
    reveal_strlit(""); reveal_strlit("根");
    assert(vstd::utf8::encode_scalar(26681) == seq![230u8, 160, 185]) by (compute);
    reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    assert(policy::byte_prefix("".spec_bytes(), "根".spec_bytes(), 0));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn typed_edge_indices_preserve_empty_and_unicode_names_and_empty_rows() {
    broadcast use {policy::name_members_membership};
    let names: Vec<&str> = vec!["", "根"];
    proof { empty_before_root(); }
    let to_empty = edge("根", policy::EdgeKind::RuntimeInput, "");
    let self_loop = edge("根", policy::EdgeKind::Compile, "根");
    let rows: Vec<Vec<&policy::Edge>> = vec![vec![], vec![&to_empty, &self_loop]];
    let roots: Vec<&str> = vec!["根", ""];
    proof {
        assert(policy::name_members(names@).contains(names@[0].spec_bytes()));
        assert(policy::name_members(names@).contains(names@[1].spec_bytes()));
        assert forall|r: int, k: int| 0 <= r < rows.len() && 0 <= k < rows@[r].len()
            implies policy::name_members(names@).contains(#[trigger] rows@[r]@[k].to_bytes()) by {
            if k == 0 { assert(rows@[r]@[k] == &to_empty); }
            else { assert(rows@[r]@[k] == &self_loop); }
        }
        assert(policy::edge_names_present(names@, rows@, roots@));
    }
    let result = policy::index_edges(&names, &rows, &roots);
    assert(result.is_some());
    let mapped = result.unwrap();
    assert(mapped.rows.len() == 2);
    assert(policy::edge_indices_match(names@, rows@[0]@, mapped.rows@[0]@));
    assert(policy::edge_indices_match(names@, rows@[1]@, mapped.rows@[1]@));
    assert(mapped.rows[0]@ == Seq::<usize>::empty());
    assert(mapped.rows[1]@ == seq![0usize, 1]);
    assert(mapped.roots@ == seq![1usize, 0]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn typed_edge_indices_reject_missing_targets_roots_and_row_counts() {
    use policy::EdgeKind::*;
    proof {
        reveal_strlit("a"); reveal_strlit("aa");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("aa"@);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    }
    let names: Vec<&str> = vec!["a"];
    let absent = edge("a", Compile, "aa");
    let rows: Vec<Vec<&policy::Edge>> = vec![vec![&absent]];
    let no_roots: Vec<&str> = vec![];
    let result = policy::index_edges(&names, &rows, &no_roots);
    assert(result.is_none());
    let rows: Vec<Vec<&policy::Edge>> = vec![vec![]];
    let roots: Vec<&str> = vec!["aa"];
    let result = policy::index_edges(&names, &rows, &roots);
    assert(result.is_none());
    let short: Vec<Vec<&policy::Edge>> = vec![];
    let result = policy::index_edges(&names, &short, &no_roots);
    assert(result.is_none());
    let long: Vec<Vec<&policy::Edge>> = vec![vec![], vec![]];
    let result = policy::index_edges(&names, &long, &no_roots);
    assert(result.is_none());
    let empty_names: Vec<&str> = vec![];
    let result = policy::index_edges(&empty_names, &short, &no_roots);
    assert(result.is_some());
    let mapped = result.unwrap();
    assert(mapped.rows.len() == 0 && mapped.roots.len() == 0);
    let result = policy::index_edges(&empty_names, &short, &roots);
    assert(result.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn full_edge_order_obeys_field_precedence_prefixes_and_unicode() {
    use policy::EdgeKind::*;
    proof {
        reveal_strlit(""); reveal_strlit("a"); reveal_strlit("a\0"); reveal_strlit("aa");
        reveal_strlit("é"); reveal_strlit("根");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("a\0"@);
        vstd::utf8::is_ascii_chars_encode_utf8("aa"@);
        assert(vstd::utf8::encode_scalar(233) == seq![195u8, 169]) by (compute);
        assert(vstd::utf8::encode_scalar(26681) == seq![230u8, 160, 185]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 4);
        assert("".spec_bytes() == Seq::<u8>::empty());
        assert("a".spec_bytes() == seq![97u8]);
        assert("a\0".spec_bytes() == seq![97u8, 0]);
        assert("aa".spec_bytes() == seq![97u8, 97]);
        assert("é".spec_bytes() == seq![195u8, 169]);
        assert("根".spec_bytes() == seq![230u8, 160, 185]);
    }
    let first = edge("", JudgeTrigger, "根");
    let next = edge("a", Compile, "");
    proof { assert(policy::byte_prefix(first.from_bytes(), next.from_bytes(), 0)); }
    edge_before(&first, &next);
    let first = edge("a", JudgeTrigger, "根");
    let next = edge("aa", Compile, "");
    proof { assert(policy::byte_prefix(first.from_bytes(), next.from_bytes(), 1)); }
    edge_before(&first, &next);
    let first = edge("é", JudgeTrigger, "根");
    let next = edge("根", Compile, "");
    proof { assert(policy::byte_prefix(first.from_bytes(), next.from_bytes(), 0)); }
    edge_before(&first, &next);
    let first = edge("a", Compile, "根");
    let next = edge("a", BuildInput, "");
    edge_before(&first, &next);
    let first = edge("a", Compile, "");
    let next = edge("a", Compile, "a");
    proof { assert(policy::byte_prefix(first.to_bytes(), next.to_bytes(), 0)); }
    edge_before(&first, &next);
    let first = edge("a", Compile, "a");
    let next = edge("a", Compile, "a\0");
    proof { assert(policy::byte_prefix(first.to_bytes(), next.to_bytes(), 1)); }
    edge_before(&first, &next);
    let first = edge("a", Compile, "a\0");
    let next = edge("a", Compile, "aa");
    proof { assert(policy::byte_prefix(first.to_bytes(), next.to_bytes(), 1)); }
    edge_before(&first, &next);
    let first = edge("a", Compile, "é");
    let next = edge("a", Compile, "根");
    proof { assert(policy::byte_prefix(first.to_bytes(), next.to_bytes(), 0)); }
    edge_before(&first, &next);
    let cloned = next.clone();
    let equal = next == cloned;
    let order = next.cmp(&cloned);
    assert(equal);
    assert(order == core::cmp::Ordering::Equal);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn edge_inventory_preserves_empty_rows_duplicates_and_exact_kind_slots() {
    use policy::EdgeKind::*;
    use std::collections::BTreeSet;
    proof {
        policy::edge_obeys_cmp();
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        assert(vstd::laws_cmp::obeys_cmp::<&policy::Edge>());
    }
    let empty: BTreeSet<&policy::Edge> = BTreeSet::new();
    let out = policy::edge_inventory(&empty);
    assert(out.len() == 0);
    let a = edge("a", Compile, "根");
    let b = edge("a", BuildInput, "");
    let mut row = BTreeSet::new();
    row.insert(&b);
    row.insert(&a);
    row.insert(&b);
    assert(row@ == Set::<&policy::Edge>::empty().insert(&a).insert(&b));
    assert(row@.len() == 2);
    let out = policy::edge_inventory(&row);
    assert(out.len() == 2);
    proof {
        assert(out@.to_set().contains(&a));
        assert(out@.contains(&a));
        assert(out@.to_set().contains(out@[0]));
        assert(out@[0] == &a || out@[0] == &b);
        let i = choose|i: int| 0 <= i < out.len() && out@[i] == &a;
        if i == 1 {
            assert(out@[0] == &b);
            assert(out@[0].order_spec(out@[1]) != core::cmp::Ordering::Less);
        }
        assert(out@[0] == &a);
        assert(out@.to_set().contains(out@[1]));
        assert(out@[1] != out@[0]);
        assert(out@[1] == &b);
    }
    let first = out[0] == &a;
    let second = out[1] == &b;
    assert(first);
    assert(second);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn all_edge_kind_pairs_obey_the_declared_order_and_equality() {
    use policy::EdgeKind::*;
    use core::cmp::Ordering;
    let kinds = vec![Compile, BuildInput, RuntimeInput, TestExecution, JudgeTrigger];
    proof {
        assert forall|i: int| 0 <= i < kinds.len()
            implies (#[trigger] kinds@[i].rank_spec()) == i by {}
    }
    let mut i: usize = 0;
    while i < kinds.len()
        invariant i <= kinds.len(), kinds.len() == 5,
            forall|k: int| 0 <= k < kinds.len() ==> (#[trigger] kinds@[k].rank_spec()) == k,
        decreases kinds.len() - i,
    {
        let mut j: usize = 0;
        while j < kinds.len()
            invariant i < kinds.len(), j <= kinds.len(), kinds.len() == 5,
                forall|k: int| 0 <= k < kinds.len() ==> (#[trigger] kinds@[k].rank_spec()) == k,
            decreases kinds.len() - j,
        {
            proof { policy::edge_kind_order_laws(kinds@[i as int], kinds@[j as int], Compile); }
            let equal = kinds[i] == kinds[j];
            assert(equal == (i == j));
            let different = kinds[i] != kinds[j];
            assert(different == (i != j));
            let order = kinds[i].cmp(&kinds[j]);
            let partial = kinds[i].partial_cmp(&kinds[j]);
            if i < j {
                assert(order == Ordering::Less);
                assert(partial == Some(Ordering::Less));
            } else if i > j {
                assert(order == Ordering::Greater);
                assert(partial == Some(Ordering::Greater));
            } else {
                assert(order == Ordering::Equal);
                assert(partial == Some(Ordering::Equal));
            }
            j += 1;
        }
        i += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn canonical_edge_kind_names_have_exact_identity_and_roundtrip() {
    use policy::EdgeKind::*;
    let kinds = vec![Compile, BuildInput, RuntimeInput, TestExecution, JudgeTrigger];
    let names = vec!["compile", "build-input", "runtime-input", "test-execution", "judge-trigger"];
    proof {
        assert forall|i: int| 0 <= i < kinds.len()
            implies (#[trigger] kinds@[i].wire_spec()) == names@[i].spec_bytes() by {}
    }
    let mut i: usize = 0;
    while i < kinds.len()
        invariant i <= kinds.len(), kinds.len() == 5, names.len() == 5,
            forall|k: int| 0 <= k < kinds.len()
                ==> (#[trigger] kinds@[k].wire_spec()) == names@[k].spec_bytes(),
        decreases kinds.len() - i,
    {
        let name = kinds[i].wire_name();
        let order = policy::compare_bytes(name.as_bytes(), names[i].as_bytes());
        assert(order == 0);
        let decoded = policy::EdgeKind::from_wire(names[i]);
        proof { assert(exists|k: policy::EdgeKind| k.wire_spec() == names@[i as int].spec_bytes()); }
        assert(decoded.is_some());
        let decoded = decoded.unwrap();
        proof { policy::edge_kind_wire_unique(decoded, kinds@[i as int]); }
        let equal = decoded == kinds[i];
        assert(equal);
        i += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn edge_kind_parser_rejects_noncanonical_names() {
    proof {
        reveal_strlit("");
        reveal_strlit("Compile");
        reveal_strlit("compil");
        reveal_strlit("compilex");
        reveal_strlit("build_input");
        reveal_strlit(" compile");
        reveal_strlit("compile\0");
        vstd::string::is_ascii_spec_bytes("");
        vstd::string::is_ascii_spec_bytes("Compile");
        vstd::string::is_ascii_spec_bytes("compil");
        vstd::string::is_ascii_spec_bytes("compilex");
        vstd::string::is_ascii_spec_bytes("build_input");
        vstd::string::is_ascii_spec_bytes(" compile");
        vstd::string::is_ascii_spec_bytes("compile\0");
        // Establish the five canonical spellings independently of the parser.
        reveal_strlit("compile");
        reveal_strlit("build-input");
        reveal_strlit("runtime-input");
        reveal_strlit("test-execution");
        reveal_strlit("judge-trigger");
        vstd::string::is_ascii_spec_bytes("compile");
        vstd::string::is_ascii_spec_bytes("build-input");
        vstd::string::is_ascii_spec_bytes("runtime-input");
        vstd::string::is_ascii_spec_bytes("test-execution");
        vstd::string::is_ascii_spec_bytes("judge-trigger");
        assert("compile".spec_bytes().len() == 7);
        assert("build-input".spec_bytes().len() == 11);
        assert("runtime-input".spec_bytes().len() == 13);
        assert("test-execution".spec_bytes().len() == 14);
        assert("judge-trigger".spec_bytes().len() == 13);
        assert("".spec_bytes().len() == 0);
        assert("Compile".spec_bytes().len() == 7);
        assert("Compile".spec_bytes()[0] == 67);
        assert("compile".spec_bytes()[0] == 99);
        assert("compil".spec_bytes().len() == 6);
        assert("compilex".spec_bytes().len() == 8);
        assert("build_input".spec_bytes().len() == 11);
        assert("build_input".spec_bytes()[5] == 95);
        assert("build-input".spec_bytes()[5] == 45);
        assert(" compile".spec_bytes().len() == 8);
        assert("compile\0".spec_bytes().len() == 8);
    }
    let names = vec!["", "Compile", "compil", "compilex", "build_input", " compile", "compile\0"];
    proof {
        assert forall|i: int, k: policy::EdgeKind| 0 <= i < names.len()
            implies (#[trigger] names@[i].spec_bytes()) != (#[trigger] k.wire_spec()) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {}
            else if i == 3 {} else if i == 4 {} else if i == 5 {} else {}
            match k {
                policy::EdgeKind::Compile => {},
                policy::EdgeKind::BuildInput => {},
                policy::EdgeKind::RuntimeInput => {},
                policy::EdgeKind::TestExecution => {},
                policy::EdgeKind::JudgeTrigger => {},
            }
        }
    }
    let mut i: usize = 0;
    while i < names.len()
        invariant i <= names.len(),
            forall|j: int, k: policy::EdgeKind| 0 <= j < names.len()
                ==> (#[trigger] names@[j].spec_bytes()) != (#[trigger] k.wire_spec()),
        decreases names.len() - i,
    {
        let parsed = policy::EdgeKind::from_wire(names[i]);
        assert(parsed.is_none());
        i += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn named_slots_keep_parallel_edges_cycles_and_root_positions() {
    let names: Vec<&str> = vec!["", "a", "根"];
    assert(names@[0].spec_bytes() == Seq::<u8>::empty()
        && names@[1].spec_bytes() == seq![97u8]
        && names@[2].spec_bytes() == seq![230u8, 160, 185]) by {
        reveal_strlit("");
        reveal_strlit("a");
        reveal_strlit("根");
        vstd::utf8::is_ascii_chars_encode_utf8(""@);
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        assert(vstd::utf8::encode_scalar(26681) == seq![230u8, 160, 185]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    }
    proof {
        assert forall|i: int, j: int| 0 <= i < j < names.len()
            implies policy::byte_lt(#[trigger] names@[i].spec_bytes(), #[trigger] names@[j].spec_bytes()) by {
            assert(policy::byte_prefix(names@[i].spec_bytes(), names@[j].spec_bytes(), 0));
        }
    }
    let rows: Vec<Vec<&str>> = vec![vec!["a", "a", ""], vec![""], vec![]];
    let roots: Vec<&str> = vec!["根", "", "根"];
    assert(policy::graph_names_present(names@, rows@, roots@)) by {
        broadcast use {policy::name_members_membership};
    }
    let found = policy::index_names(&names, &rows, &roots);
    assert(found.is_some());
    let mapped = found.unwrap();
    assert(policy::valid_graph(mapped.rows@));
    assert(mapped.rows.len() == 3);
    assert(mapped.rows@[0].len() == 3);
    assert(mapped.rows@[1].len() == 1);
    assert(mapped.rows@[2].len() == 0);
    assert(mapped.rows@[0]@ == seq![1usize, 1, 0]);
    assert(mapped.rows@[1]@ == seq![0usize]);
    assert(mapped.roots.len() == 3);
    assert(mapped.roots@ == seq![2usize, 0, 2]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn named_graph_rejects_missing_targets_roots_and_row_counts() {
    proof {
        reveal_strlit("a");
        reveal_strlit("b");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("b"@);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    }
    let names: Vec<&str> = vec!["a"];
    assert(names@[0].spec_bytes() == seq![97u8]);
    let valid = policy::valid_names(&names);
    assert(valid);
    let no_roots: Vec<&str> = vec![];
    let missing_target: Vec<Vec<&str>> = vec![vec!["b"]];
    assert(missing_target@[0]@[0].spec_bytes() == seq![98u8]);
    let found = policy::index_names(&names, &missing_target, &no_roots);
    assert(found.is_none());
    let rows: Vec<Vec<&str>> = vec![vec!["a"]];
    let missing_root: Vec<&str> = vec!["b"];
    let found = policy::index_names(&names, &rows, &missing_root);
    assert(found.is_none());
    let no_rows: Vec<Vec<&str>> = vec![];
    let found = policy::index_names(&names, &no_rows, &no_roots);
    assert(found.is_none());
    let extra_rows: Vec<Vec<&str>> = vec![vec![], vec![]];
    let found = policy::index_names(&names, &extra_rows, &no_roots);
    assert(found.is_none());
    let empty: Vec<&str> = vec![];
    let found = policy::index_names(&empty, &no_rows, &no_roots);
    assert(found.is_some());
    let found = policy::index_names(&empty, &no_rows, &missing_root);
    assert(found.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn built_inventory_is_ordered_unique_and_preserves_every_supplied_name() {
    broadcast use {policy::name_members_membership};
    let input: Vec<&str> = vec!["根", "b", "", "aa", "a", "b", "根", "a"];
    let names = policy::name_inventory(&input);
    let valid = policy::valid_names(&names);
    assert(valid);
    assert(policy::name_members(names@) == policy::name_members(input@));
    assert(input@[0].spec_bytes() == "根".spec_bytes());
    assert(policy::name_members(names@).contains("根".spec_bytes()));
    assert(input@[1].spec_bytes() == "b".spec_bytes());
    assert(policy::name_members(names@).contains("b".spec_bytes()));
    assert(input@[2].spec_bytes() == "".spec_bytes());
    assert(policy::name_members(names@).contains("".spec_bytes()));
    let found = policy::name_index(&names, "根");
    assert(found.is_some());
    let found = policy::name_index(&names, "b");
    assert(found.is_some());
    let found = policy::name_index(&names, "");
    assert(found.is_some());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn inventory_construction_handles_empty_and_repeated_singleton_inputs() {
    broadcast use {policy::name_members_membership};
    let empty: Vec<&str> = vec![];
    let names = policy::name_inventory(&empty);
    assert(names.len() == 0);
    let repeated: Vec<&str> = vec!["根", "根", "根"];
    assert(policy::name_members(repeated@) =~= Set::<Seq<u8>>::empty().insert("根".spec_bytes()));
    let names = policy::name_inventory(&repeated);
    assert(names.len() == 1);
    assert(policy::name_members(names@).contains(names@[0].spec_bytes()));
    assert(names@[0].spec_bytes() == "根".spec_bytes());
    let found = policy::name_index(&names, "根");
    assert(found == Some(0usize));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn descending_duplicate_input_has_exact_ascending_slots() {
    broadcast use {policy::name_members_membership};
    proof {
        reveal_strlit("a");
        reveal_strlit("b");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("b"@);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    }
    let input: Vec<&str> = vec!["b", "a", "b"];
    assert(input@[0].spec_bytes() == seq![98u8]);
    assert(input@[1].spec_bytes() == seq![97u8]);
    assert(input@[2].spec_bytes() == seq![98u8]);
    assert(policy::name_members(input@) =~= set![seq![97u8], seq![98u8]]);
    let names = policy::name_inventory(&input);
    assert(names.len() == 2);
    assert(policy::name_members(names@).contains(names@[0].spec_bytes()));
    assert(policy::name_members(names@).contains(names@[1].spec_bytes()));
    assert(!policy::byte_lt(seq![98u8], seq![97u8]));
    assert(!policy::byte_lt(seq![97u8], seq![97u8]));
    assert(!policy::byte_lt(seq![98u8], seq![98u8]));
    assert(names@[0].spec_bytes() == seq![97u8]);
    assert(names@[1].spec_bytes() == seq![98u8]);
    let found = policy::name_index(&names, "a");
    assert(found == Some(0usize));
    let found = policy::name_index(&names, "b");
    assert(found == Some(1usize));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn byte_order_handles_empty_prefixes_and_the_full_byte_range() {
    let empty: Vec<u8> = vec![];
    let zero: Vec<u8> = vec![0];
    let prefix: Vec<u8> = vec![0, 255];
    let high: Vec<u8> = vec![128];
    let highest: Vec<u8> = vec![255];
    let order = policy::compare_bytes(&empty, &empty);
    assert(order == 0);
    assert(!policy::byte_lt(zero@, empty@));
    let order = policy::compare_bytes(&empty, &zero);
    assert(order == -1);
    let order = policy::compare_bytes(&zero, &prefix);
    assert(order == -1);
    let order = policy::compare_bytes(&prefix, &zero);
    assert(order == 1);
    let order = policy::compare_bytes(&prefix, &high);
    assert(order == -1);
    let order = policy::compare_bytes(&highest, &high);
    assert(order == 1);
    let order = policy::compare_bytes(&prefix, &prefix);
    assert(order == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn name_inventory_rejects_duplicate_names_and_descending_bytes() {
    let duplicate: Vec<&str> = vec!["根", "根"];
    assert(duplicate@[0].spec_bytes() == duplicate@[1].spec_bytes());
    let valid = policy::valid_names(&duplicate);
    assert(!valid);
    proof {
        reveal_strlit("a");
        reveal_strlit("b");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("b"@);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    }
    let descending: Vec<&str> = vec!["b", "a"];
    assert(descending@[0].spec_bytes() == seq![98u8]);
    assert(descending@[1].spec_bytes() == seq![97u8]);
    let valid = policy::valid_names(&descending);
    assert(!valid);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn name_lookup_covers_empty_singleton_prefixes_unicode_and_absence() {
    proof {
        reveal_strlit("");
        reveal_strlit("a");
        reveal_strlit("aa");
        reveal_strlit("b");
        reveal_strlit("c");
        reveal_strlit("é");
        reveal_strlit("根");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("aa"@);
        vstd::utf8::is_ascii_chars_encode_utf8("b"@);
        vstd::utf8::is_ascii_chars_encode_utf8("c"@);
        assert(vstd::utf8::encode_scalar(233) == seq![195u8, 169]) by (compute);
        assert(vstd::utf8::encode_scalar(26681) == seq![230u8, 160, 185]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 4);
    }
    let empty: Vec<&str> = vec![];
    let valid = policy::valid_names(&empty);
    assert(valid);
    let found = policy::name_index(&empty, "a");
    assert(found.is_none());
    let one: Vec<&str> = vec!["根"];
    assert(one@[0].spec_bytes() == "根".spec_bytes());
    let valid = policy::valid_names(&one);
    assert(valid);
    let found = policy::name_index(&one, "根");
    assert(found == Some(0usize));
    let names: Vec<&str> = vec!["", "a", "aa", "b", "é", "根"];
    assert(names@[0].spec_bytes() == Seq::<u8>::empty());
    assert(names@[1].spec_bytes() == seq![97u8]);
    assert(names@[2].spec_bytes() == seq![97u8, 97]);
    assert(names@[3].spec_bytes() == seq![98u8]);
    assert(names@[4].spec_bytes() == seq![195u8, 169]);
    assert(names@[5].spec_bytes() == seq![230u8, 160, 185]);
    proof {
        assert forall|i: int, j: int| 0 <= i < j < names.len()
            implies policy::byte_lt(#[trigger] names@[i].spec_bytes(), #[trigger] names@[j].spec_bytes()) by {
            let a = names@[i].spec_bytes();
            let b = names@[j].spec_bytes();
            let first = if i == 1 && j == 2 { 1int } else { 0int };
            assert(policy::byte_prefix(a, b, first));
            assert(0 <= first <= a.len() && first < b.len()
                && (first == a.len() || a[first] < b[first]));
        }
    }
    let valid = policy::valid_names(&names);
    assert(valid);
    let found = policy::name_index(&names, "");
    assert(found == Some(0usize));
    let found = policy::name_index(&names, "aa");
    assert(found == Some(2usize));
    let found = policy::name_index(&names, "é");
    assert(found == Some(4usize));
    let found = policy::name_index(&names, "根");
    assert(found == Some(5usize));
    let found = policy::name_index(&names, "c");
    assert(found.is_none());
}

/// Independent paths give upper bounds; an independently supplied feasible
/// distance labeling gives lower bounds on every real predecessor path.
proof fn exact_distance(
    g: Seq<Vec<usize>>, root: usize, search: policy::Search,
    potential: Seq<usize>, v: usize, path: Seq<usize>,
)
    requires policy::valid_graph(g), policy::complete(g, root, search),
        potential.len() == g.len(), potential[root as int] == 0,
        policy::closed(g, potential), v < g.len(),
        policy::walk(g, path), path[0] == root, path.last() == v,
        potential[v as int] == path.len() - 1,
    ensures search.distances@[v as int] == potential[v as int], search.order@.contains(v),
{
    reveal(policy::complete);
    policy::walk_bound(g, search.distances@, root, path);
    let witness = policy::tree_path(g, root, search.distances@, search.parents@, v);
    policy::walk_bound(g, potential, root, witness);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn empty_graph_and_invalid_roots() {
    let empty: Vec<Vec<usize>> = Vec::new();
    let valid = policy::valid_indices(&empty);
    assert(valid);
    let result = policy::breadth_first(&empty, 0);
    assert(result.is_none());
    let g: Vec<Vec<usize>> = vec![vec![]];
    let valid = policy::valid_indices(&g);
    assert(valid);
    let result = policy::breadth_first(&g, 1);
    assert(result.is_none());
    let result = policy::breadth_first(&g, usize::MAX);
    assert(result.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn malformed_destinations_fail_before_traversal() {
    let g: Vec<Vec<usize>> = vec![vec![1]];
    let valid = policy::valid_indices(&g);
    assert(!valid);
    let g: Vec<Vec<usize>> = vec![vec![], vec![usize::MAX]];
    let valid = policy::valid_indices(&g);
    assert(!valid);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn self_cycle_and_disconnected_node() {
    let g: Vec<Vec<usize>> = vec![vec![0], vec![]];
    let valid = policy::valid_indices(&g);
    assert(valid);
    let result = policy::breadth_first(&g, 0);
    assert(result.is_some());
    let search = result.unwrap();
    proof {
        assert(policy::fifo(g@, 0) == (seq![0usize, 2usize], seq![None, None], seq![0usize])) by {
            reveal_with_fuel(policy::fifo_nodes, 3);
            reveal_with_fuel(policy::ordered_slots, 2);
        }
    }
    assert(search.distances[0] == 0);
    assert(search.parents[0].is_none());
    assert(search.distances[1] == 2);
    assert(search.parents[1].is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn diamond_cycle_and_parallel_edges() {
    let g: Vec<Vec<usize>> = vec![vec![1, 1, 2], vec![3], vec![3], vec![0]];
    let valid = policy::valid_indices(&g);
    assert(valid);
    let result = policy::breadth_first(&g, 0);
    assert(result.is_some());
    let search = result.unwrap();
    proof {
        let potential = seq![0usize, 1, 1, 2];
        assert(policy::closed(g@, potential));
        exact_distance(g@, 0, search, potential, 0, seq![0usize]);
        exact_distance(g@, 0, search, potential, 1, seq![0usize, 1]);
        exact_distance(g@, 0, search, potential, 2, seq![0usize, 2]);
        exact_distance(g@, 0, search, potential, 3, seq![0usize, 1, 3]);
    }
    assert(search.distances[0] == 0);
    assert(search.distances[1] == 1);
    assert(search.distances[2] == 1);
    assert(search.distances[3] == 2);
    assert(search.order@.contains(0) && search.order@.contains(1)
        && search.order@.contains(2) && search.order@.contains(3));
    // Separate examples below require the complete first-discovery result.
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn fifo_first_discovery_preserves_the_first_parallel_slot() {
    let g: Vec<Vec<usize>> = vec![vec![2, 1, 2], vec![3], vec![3], vec![0]];
    let valid = policy::valid_indices(&g);
    assert(valid);
    let result = policy::breadth_first(&g, 0);
    assert(result.is_some());
    let search = result.unwrap();
    proof {
        assert(policy::fifo(g@, 0) == (
            seq![0usize, 1, 1, 2],
            seq![None, Some((0usize, 1usize)), Some((0usize, 0usize)), Some((2usize, 0usize))],
            seq![0usize, 2, 1, 3],
        )) by {
            reveal_with_fuel(policy::fifo_nodes, 5);
            reveal_with_fuel(policy::ordered_slots, 5);
        }
    }
    assert(search.parents[2] == Some((0usize, 0usize)));
    assert(search.parents[1] == Some((0usize, 1usize)));
    assert(search.parents[3] == Some((2usize, 0usize)));
    assert(search.order@ == seq![0usize, 2, 1, 3]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn reversed_adjacency_changes_the_equal_length_parent() {
    let g: Vec<Vec<usize>> = vec![vec![1, 2, 1], vec![3], vec![3], vec![0]];
    let valid = policy::valid_indices(&g);
    assert(valid);
    let result = policy::breadth_first(&g, 0);
    assert(result.is_some());
    let search = result.unwrap();
    proof {
        assert(policy::fifo(g@, 0) == (
            seq![0usize, 1, 1, 2],
            seq![None, Some((0usize, 0usize)), Some((0usize, 1usize)), Some((1usize, 0usize))],
            seq![0usize, 1, 2, 3],
        )) by {
            reveal_with_fuel(policy::fifo_nodes, 5);
            reveal_with_fuel(policy::ordered_slots, 5);
        }
    }
    assert(search.parents[3] == Some((1usize, 0usize)));
    assert(search.parents[0].is_none());
    assert(search.order@ == seq![0usize, 1, 2, 3]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn later_longer_paths_do_not_replace_a_direct_parent() {
    let g: Vec<Vec<usize>> = vec![vec![1, 3], vec![2], vec![3], vec![0]];
    let valid = policy::valid_indices(&g);
    assert(valid);
    let result = policy::breadth_first(&g, 0);
    assert(result.is_some());
    let search = result.unwrap();
    proof {
        assert(policy::fifo(g@, 0) == (
            seq![0usize, 1, 2, 1],
            seq![None, Some((0usize, 0usize)), Some((1usize, 0usize)), Some((0usize, 1usize))],
            seq![0usize, 1, 3, 2],
        )) by {
            reveal_with_fuel(policy::fifo_nodes, 5);
            reveal_with_fuel(policy::ordered_slots, 5);
        }
    }
    assert(search.distances[3] == 1);
    assert(search.parents[3] == Some((0usize, 1usize)));
    assert(search.parents[0].is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn source_rows_cover_empty_isolated_unicode_and_missing_source_boundaries() {
    broadcast use {policy::name_members_membership};
    proof {
        reveal(policy::source_row_matches);
        reveal_strlit("孤"); reveal_strlit("根\0");
        assert(vstd::utf8::encode_scalar(23396) == seq![229u8, 173, 164]) by (compute);
        assert(vstd::utf8::encode_scalar(26681) == seq![230u8, 160, 185]) by (compute);
        assert(vstd::utf8::encode_scalar(0) == seq![0u8]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    }
    let none: Vec<&str> = vec![];
    let empty: Vec<policy::UnionEdge> = vec![];
    let result = policy::source_rows(&none, &empty);
    assert(result.is_some());
    let rows = result.unwrap();
    assert(rows.len() == 0);
    let isolated: Vec<&str> = vec!["孤"];
    let rows = policy::source_rows(&isolated, &empty).unwrap();
    assert(rows.len() == 1);
    proof {
        assert(policy::source_edge_keys(empty@, "孤".spec_bytes()) =~= Set::<policy::EdgeKey>::empty());
    }
    assert(rows[0].len() == 0);
    let names: Vec<&str> = vec!["根\0"];
    let item = edge("根\0", policy::EdgeKind::Compile, "target need not be present");
    let edges = vec![policy::UnionEdge { edge: item.clone(), origin: policy::Origin::Both }];
    proof {
        assert(policy::name_members(names@).contains(item.from_bytes()));
        assert(policy::union_edge_keys(edges@) =~= seq![item.key()]);
        Seq::<policy::EdgeKey>::empty().lemma_push_to_set_commute(item.key());
        assert(Seq::<policy::EdgeKey>::empty().to_set() =~= Set::<policy::EdgeKey>::empty());
        assert(policy::union_edge_keys(edges@).to_set() =~= Set::<policy::EdgeKey>::empty().insert(item.key()));
        assert(policy::source_edge_keys(edges@, "根\0".spec_bytes())
            =~= Set::<policy::EdgeKey>::empty().insert(item.key()));
    }
    let rows = policy::source_rows(&names, &edges).unwrap();
    assert(rows.len() == 1 && rows[0].len() == 1);
    proof {
        assert(policy::reference_edge_keys(rows@[0]@)[0] == rows@[0]@[0].key());
        assert(policy::reference_edge_keys(rows@[0]@).to_set().contains(rows@[0]@[0].key()));
    }
    assert(rows[0][0].key() == item.key());
    let rejected = policy::source_rows(&none, &edges);
    assert(rejected.is_none());
    let rejected = policy::source_rows(&isolated, &edges);
    assert(rejected.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn source_rows_group_unsorted_duplicate_edges_into_exact_typed_slots() {
    broadcast use {policy::name_members_membership};
    use policy::EdgeKind::*;
    proof { abc_byte_order(); }
    let names: Vec<&str> = vec!["a", "b", "c"];
    proof {
        assert forall|i: int, j: int| 0 <= i < j < names.len()
            implies policy::byte_lt(#[trigger] names@[i].spec_bytes(), #[trigger] names@[j].spec_bytes()) by {
            assert(policy::byte_prefix(names@[i].spec_bytes(), names@[j].spec_bytes(), 0));
        }
    }
    let first = edge("a", Compile, "b");
    let next = edge("a", Compile, "c");
    let parallel = edge("a", RuntimeInput, "b");
    let cycle = edge("c", JudgeTrigger, "a");
    let duplicate = edge("a", Compile, "b");
    let edges = vec![
        policy::UnionEdge { edge: cycle.clone(), origin: policy::Origin::Base },
        policy::UnionEdge { edge: parallel.clone(), origin: policy::Origin::Both },
        policy::UnionEdge { edge: next.clone(), origin: policy::Origin::Candidate },
        policy::UnionEdge { edge: first.clone(), origin: policy::Origin::Base },
        policy::UnionEdge { edge: duplicate, origin: policy::Origin::Candidate },
    ];
    proof {
        assert(policy::name_members(names@).contains("a".spec_bytes()));
        assert(policy::name_members(names@).contains("c".spec_bytes()));
        assert forall|i: int| 0 <= i < edges.len() implies
            policy::name_members(names@).contains((#[trigger] edges@[i]).edge.from_bytes()) by {
            assert(edges@[i].edge.from_bytes() == "a".spec_bytes()
                || edges@[i].edge.from_bytes() == "c".spec_bytes());
        }
        assert(policy::union_edge_keys(edges@) =~= seq![cycle.key(), parallel.key(), next.key(), first.key(), first.key()]);
        assert(policy::union_edge_keys(edges@).to_set() =~=
            Set::<policy::EdgeKey>::empty().insert(cycle.key()).insert(parallel.key()).insert(next.key()).insert(first.key()));
        assert(policy::source_edge_keys(edges@, "a".spec_bytes()) =~=
            Set::<policy::EdgeKey>::empty().insert(first.key()).insert(next.key()).insert(parallel.key()));
        assert(policy::source_edge_keys(edges@, "b".spec_bytes()) =~= Set::<policy::EdgeKey>::empty());
        assert(policy::source_edge_keys(edges@, "c".spec_bytes()) =~=
            Set::<policy::EdgeKey>::empty().insert(cycle.key()));
        assert(Set::<policy::EdgeKey>::empty().insert(first.key()).insert(next.key()).insert(parallel.key()).len() == 3);
    }
    let rows = policy::source_rows(&names, &edges).unwrap();
    assert(rows.len() == 3);
    proof { reveal(policy::source_row_matches); }
    assert(rows[0].len() == 3 && rows[1].len() == 0 && rows[2].len() == 1);
    proof {
        reveal(policy::ordered_edges);
        assert forall|i: int| 0 <= i < rows@[0].len() implies
            (#[trigger] rows@[0]@[i]).key() == first.key()
                || rows@[0]@[i].key() == next.key() || rows@[0]@[i].key() == parallel.key() by {
            assert(policy::reference_edge_keys(rows@[0]@)[i] == rows@[0]@[i].key());
            assert(policy::reference_edge_keys(rows@[0]@).to_set().contains(rows@[0]@[i].key()));
        }
        assert(rows@[0]@[0].order_spec(rows@[0]@[1]) == core::cmp::Ordering::Less);
        assert(rows@[0]@[1].order_spec(rows@[0]@[2]) == core::cmp::Ordering::Less);
        policy::edge_order_laws(rows@[0]@[0], rows@[0]@[1], rows@[0]@[2]);
        policy::edge_order_laws(rows@[0]@[1], rows@[0]@[2], rows@[0]@[2]);
        assert(policy::reference_edge_keys(rows@[2]@)[0] == rows@[2]@[0].key());
        assert(policy::reference_edge_keys(rows@[2]@).to_set().contains(rows@[2]@[0].key()));
    }
    assert(rows[0][0].key() == first.key());
    assert(rows[0][1].key() == next.key());
    assert(rows[0][2].key() == parallel.key());
    assert(rows[2][0].key() == cycle.key());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn graph_names_preserve_empty_inputs() {
    let edges: Vec<policy::UnionEdge> = vec![];
    let roots: Vec<&str> = vec![];
    assert(policy::endpoint_names(edges@) =~= Set::<Seq<u8>>::empty());
    assert(policy::name_members(roots@) =~= Set::<Seq<u8>>::empty());
    assert((policy::endpoint_names(edges@) + policy::name_members(roots@)) =~= Set::<Seq<u8>>::empty());
    assert(Set::<Seq<u8>>::empty().len() == 0);
    let names = policy::graph_names(&edges, &roots);
    assert(names.len() == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn graph_names_preserve_duplicate_isolated_unicode_and_empty_roots() {
    broadcast use {policy::name_members_membership, policy::endpoint_names_membership};
    proof {
        reveal_strlit("x"); reveal_strlit("q"); reveal_strlit("根\0");
        reveal_strlit("");
        vstd::utf8::is_ascii_chars_encode_utf8("x"@);
        vstd::utf8::is_ascii_chars_encode_utf8("q"@);
        assert(vstd::utf8::encode_scalar(26681) == seq![230u8, 160, 185]) by (compute);
        assert(vstd::utf8::encode_scalar(0) == seq![0u8]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
        assert("x".spec_bytes() == seq![120u8]);
        assert("q".spec_bytes() == seq![113u8]);
        assert("根\0".spec_bytes() == seq![230u8, 160, 185, 0]);
        assert("".spec_bytes() == Seq::<u8>::empty());
    }
    let edges: Vec<policy::UnionEdge> = vec![];
    let roots = vec!["x", "", "x", "根\0"];
    assert(policy::endpoint_names(edges@) =~= Set::<Seq<u8>>::empty());
    assert(policy::name_members(roots@) =~= set!["x".spec_bytes(), "".spec_bytes(), "根\0".spec_bytes()]);
    let names = policy::graph_names(&edges, &roots);
    assert(policy::name_members(names@) =~= set!["x".spec_bytes(), "".spec_bytes(), "根\0".spec_bytes()]);
    assert(!policy::name_members(names@).contains("q".spec_bytes()));
    let absent = policy::name_index(&names, "q");
    if let Some(i) = absent {
        assert(policy::name_members(names@).contains(names@[i as int].spec_bytes()));
    }
    assert(absent.is_none());
    let valid = policy::valid_names(&names);
    assert(valid);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn graph_names_preserve_both_endpoints_duplicate_kinds_origins_and_roots() {
    broadcast use {policy::name_members_membership, policy::endpoint_names_membership};
    proof {
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("q"); reveal_strlit("z");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("b"@);
        vstd::utf8::is_ascii_chars_encode_utf8("q"@);
        vstd::utf8::is_ascii_chars_encode_utf8("z"@);
        reveal_with_fuel(vstd::utf8::encode_utf8, 2);
        assert("a".spec_bytes() == seq![97u8]);
        assert("b".spec_bytes() == seq![98u8]);
        assert("q".spec_bytes() == seq![113u8]);
        assert("z".spec_bytes() == seq![122u8]);
    }
    let first = edge("z", policy::EdgeKind::Compile, "b");
    let second = edge("b", policy::EdgeKind::RuntimeInput, "a");
    let duplicate = edge("z", policy::EdgeKind::JudgeTrigger, "b");
    let edges = vec![
        policy::UnionEdge { edge: first, origin: policy::Origin::Base },
        policy::UnionEdge { edge: second, origin: policy::Origin::Both },
        policy::UnionEdge { edge: duplicate, origin: policy::Origin::Candidate },
    ];
    let roots = vec!["q", "a", "q"];
    assert(roots@[0].spec_bytes() == seq![113u8]);
    assert(roots@[1].spec_bytes() == seq![97u8]);
    assert(roots@[2].spec_bytes() == seq![113u8]);
    assert(policy::endpoint_names(edges@) =~= set![seq![122u8], seq![98u8], seq![97u8]]);
    assert(policy::name_members(roots@) =~= set![seq![113u8], seq![97u8]]);
    assert((policy::endpoint_names(edges@) + policy::name_members(roots@)) =~=
        set![seq![97u8], seq![98u8], seq![113u8], seq![122u8]]);
    assert(set![seq![97u8], seq![98u8], seq![113u8], seq![122u8]].len() == 4);
    let names = policy::graph_names(&edges, &roots);
    assert(names.len() == 4);
    assert(policy::name_members(names@) =~= set![seq![97u8], seq![98u8], seq![113u8], seq![122u8]]);
    assert(policy::source_names_present(names@, edges@));
    let valid = policy::valid_names(&names);
    assert(valid);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn topology_preserves_the_exact_empty_graph() {
    let edges: Vec<policy::UnionEdge> = vec![];
    let roots: Vec<&str> = vec![];
    assert(policy::endpoint_names(edges@) =~= Set::<Seq<u8>>::empty());
    assert(policy::name_members(roots@) =~= Set::<Seq<u8>>::empty());
    assert((policy::endpoint_names(edges@) + policy::name_members(roots@)) =~= Set::<Seq<u8>>::empty());
    assert(Set::<Seq<u8>>::empty().len() == 0);
    let graph = policy::topology(&edges, &roots);
    assert(graph.names.len() == 0);
    assert(graph.edge_rows.len() == 0);
    assert(graph.indices.rows.len() == 0);
    assert(graph.indices.roots.len() == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn topology_preserves_isolated_duplicate_unicode_nul_roots() {
    broadcast use policy::fifo_predecessors_membership;
    broadcast use {policy::name_members_membership, policy::endpoint_names_membership};
    let edges: Vec<policy::UnionEdge> = vec![];
    let roots = vec!["根\0", "根\0"];
    assert(policy::endpoint_names(edges@) =~= Set::<Seq<u8>>::empty());
    assert(policy::name_members(roots@) =~= Set::<Seq<u8>>::empty().insert("根\0".spec_bytes()));
    assert((policy::endpoint_names(edges@) + policy::name_members(roots@)) =~=
        Set::<Seq<u8>>::empty().insert("根\0".spec_bytes()));
    assert(Set::<Seq<u8>>::empty().insert("根\0".spec_bytes()).len() == 1);
    let graph = policy::topology(&edges, &roots);
    assert(graph.names.len() == 1);
    assert(policy::name_members(graph.names@).contains(graph.names@[0].spec_bytes()));
    assert(graph.names@[0].spec_bytes() == "根\0".spec_bytes());
    proof {
        reveal(policy::source_row_matches);
        assert(policy::source_edge_keys(edges@, "根\0".spec_bytes()) =~= Set::<policy::EdgeKey>::empty());
    }
    assert(graph.edge_rows.len() == 1 && graph.edge_rows[0].len() == 0);
    assert(graph.indices.rows.len() == 1 && graph.indices.rows[0].len() == 0);
    assert(graph.indices.roots.len() == 2);
    assert(graph.indices.roots[0] == 0 && graph.indices.roots[1] == 0);
    let propagation = policy::propagate(&graph, graph.indices.roots[0]);
    proof {
        reveal_with_fuel(policy::fifo_nodes, 3);
        reveal_with_fuel(policy::ordered_slots, 2);
    }
    assert(propagation.rows.len() == 1);
    assert(propagation.rows[0].node.spec_bytes() == "根\0".spec_bytes());
    assert(propagation.rows[0].outgoing.len() == 0);
    assert(policy::predecessor_keys(propagation.predecessors.view()).to_set()
        =~= set![("根\0".spec_bytes(), None::<policy::EdgeKey>)]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn topology_preserves_exact_parallel_cycle_self_loop_and_root_slots() {
    broadcast use {policy::name_members_membership, policy::endpoint_names_membership};
    use policy::EdgeKind::*;
    proof {
        reveal_strlit("a"); reveal_strlit("b");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("b"@);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    }
    let forward = edge("a", RuntimeInput, "b");
    let parallel = edge("a", TestExecution, "b");
    let backward = edge("b", Compile, "a");
    let self_loop = edge("b", Compile, "b");
    let edges = vec![
        policy::UnionEdge { edge: self_loop.clone(), origin: policy::Origin::Both },
        policy::UnionEdge { edge: parallel.clone(), origin: policy::Origin::Candidate },
        policy::UnionEdge { edge: backward.clone(), origin: policy::Origin::Base },
        policy::UnionEdge { edge: forward.clone(), origin: policy::Origin::Both },
        policy::UnionEdge { edge: forward.clone(), origin: policy::Origin::Base },
    ];
    let roots = vec!["b", "a", "b"];
    proof {
        assert(policy::endpoint_names(edges@) =~= set![seq![97u8], seq![98u8]]);
        assert(policy::name_members(roots@) =~= set![seq![97u8], seq![98u8]]);
        assert((policy::endpoint_names(edges@) + policy::name_members(roots@)) =~= set![seq![97u8], seq![98u8]]);
        assert(set![seq![97u8], seq![98u8]].len() == 2);
        assert(policy::union_edge_keys(edges@) =~=
            seq![self_loop.key(), parallel.key(), backward.key(), forward.key(), forward.key()]);
        assert(policy::union_edge_keys(edges@).to_set() =~=
            set![self_loop.key(), parallel.key(), backward.key(), forward.key()]);
        assert(policy::source_edge_keys(edges@, "a".spec_bytes()) =~= set![forward.key(), parallel.key()]);
        assert(policy::source_edge_keys(edges@, "b".spec_bytes()) =~= set![backward.key(), self_loop.key()]);
        assert(set![forward.key(), parallel.key()].len() == 2);
        assert(set![backward.key(), self_loop.key()].len() == 2);
    }
    let graph = policy::topology(&edges, &roots);
    assert(graph.names.len() == 2);
    assert(policy::name_members(graph.names@).contains(graph.names@[0].spec_bytes()));
    assert(policy::name_members(graph.names@).contains(graph.names@[1].spec_bytes()));
    assert(!policy::byte_lt(seq![98u8], seq![97u8]));
    assert(!policy::byte_lt(seq![97u8], seq![97u8]));
    assert(!policy::byte_lt(seq![98u8], seq![98u8]));
    assert(graph.names@[0].spec_bytes() == seq![97u8]);
    assert(graph.names@[1].spec_bytes() == seq![98u8]);
    proof {
        reveal(policy::source_row_matches);
        reveal(policy::ordered_edges);
    }
    assert(graph.edge_rows.len() == 2);
    assert(graph.edge_rows[0].len() == 2 && graph.edge_rows[1].len() == 2);
    proof {
        assert forall|slot: int| 0 <= slot < 2 implies {
            let key = (#[trigger] graph.edge_rows@[1]@[slot]).key();
            key == backward.key() || key == self_loop.key()
        } by {
            assert(policy::reference_edge_keys(graph.edge_rows@[1]@)[slot] == graph.edge_rows@[1]@[slot].key());
            assert(policy::reference_edge_keys(graph.edge_rows@[1]@).to_set().contains(graph.edge_rows@[1]@[slot].key()));
        }
        policy::edge_order_laws(graph.edge_rows@[1]@[0], graph.edge_rows@[1]@[1], graph.edge_rows@[1]@[1]);
        assert(graph.edge_rows@[1]@[0].key() == backward.key());
        assert(graph.edge_rows@[1]@[1].key() == self_loop.key());
        assert forall|slot: int| 0 <= slot < 2
            implies (#[trigger] graph.edge_rows@[0]@[slot]).to_bytes() == seq![98u8] by {
            assert(policy::reference_edge_keys(graph.edge_rows@[0]@)[slot] == graph.edge_rows@[0]@[slot].key());
            assert(policy::reference_edge_keys(graph.edge_rows@[0]@).to_set().contains(graph.edge_rows@[0]@[slot].key()));
        }
    }
    assert(graph.indices.rows[0][0] == 1 && graph.indices.rows[0][1] == 1);
    assert(graph.indices.rows[1][0] == 0 && graph.indices.rows[1][1] == 1);
    assert(graph.indices.roots.len() == 3);
    assert(graph.indices.roots[0] == 1 && graph.indices.roots[1] == 0 && graph.indices.roots[2] == 1);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn propagation_preserves_fifo_source_names_parallel_slots_cycles_and_self_loops() {
    broadcast use policy::fifo_predecessors_membership;
    use policy::EdgeKind::*;
    proof { predecessor_ascii_order(); }
    let forward = edge("a", RuntimeInput, "b");
    let parallel = edge("a", TestExecution, "b");
    let backward = edge("b", Compile, "a");
    let self_loop = edge("b", Compile, "b");
    let graph = policy::Topology {
        names: vec!["a", "b"],
        edge_rows: vec![vec![&forward, &parallel], vec![&backward, &self_loop]],
        indices: policy::NameIndices { rows: vec![vec![1, 1], vec![0, 1]], roots: vec![1] },
    };
    assert(policy::ordered_names(graph.names@));
    assert(policy::valid_graph(graph.indices.rows@));
    let propagation = policy::propagate(&graph, graph.indices.roots[0]);
    proof {
        reveal_with_fuel(policy::fifo_nodes, 4);
        reveal_with_fuel(policy::ordered_slots, 4);
        assert(policy::fifo(graph.indices.rows@, 1).2[0] == 1);
        assert(policy::fifo(graph.indices.rows@, 1).2[1] == 0);
    }
    assert(propagation.rows.len() == 2);
    assert(propagation.rows[0].node.spec_bytes() == "b".spec_bytes());
    assert(propagation.rows[1].node.spec_bytes() == "a".spec_bytes());
    assert(propagation.rows[0].outgoing.len() == 2);
    assert(propagation.rows[1].outgoing.len() == 2);
    assert(propagation.rows[0].outgoing[0].key() == backward.key());
    assert(propagation.rows[0].outgoing[1].key() == self_loop.key());
    assert(propagation.rows[1].outgoing[0].key() == forward.key());
    assert(propagation.rows[1].outgoing[1].key() == parallel.key());
    assert(policy::predecessor_keys(propagation.predecessors.view()).to_set()
        =~= set![("b".spec_bytes(), None::<policy::EdgeKey>),
            ("a".spec_bytes(), Some(backward.key()))]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn propagation_omits_unreachable_rows_and_keeps_first_parallel_and_shortest_parents() {
    broadcast use policy::fifo_predecessors_membership;
    use policy::EdgeKind::*;
    proof { predecessor_ascii_order(); }
    let first = edge("", Compile, "a");
    let parallel = edge("", RuntimeInput, "a");
    let direct = edge("", TestExecution, "b");
    let longer = edge("a", BuildInput, "b");
    let backward = edge("b", JudgeTrigger, "");
    let self_loop = edge("b", Compile, "b");
    let graph = policy::Topology {
        names: vec!["", "a", "b", "z"],
        edge_rows: vec![vec![&first, &parallel, &direct], vec![&longer], vec![&backward, &self_loop], vec![]],
        indices: policy::NameIndices { rows: vec![vec![1, 1, 2], vec![2], vec![0, 2], vec![]], roots: vec![0, 3] },
    };
    proof {
        assert forall|i: int, j: int| 0 <= i < j < graph.names.len()
            implies policy::byte_lt(#[trigger] graph.names@[i].spec_bytes(), #[trigger] graph.names@[j].spec_bytes()) by {
            assert(policy::byte_prefix(graph.names@[i].spec_bytes(), graph.names@[j].spec_bytes(), 0));
        }
    }
    assert(policy::valid_graph(graph.indices.rows@));
    let propagation = policy::propagate(&graph, graph.indices.roots[0]);
    proof {
        reveal_with_fuel(policy::fifo_nodes, 5);
        reveal_with_fuel(policy::ordered_slots, 5);
        assert(policy::fifo(graph.indices.rows@, 0).2[0] == 0);
        assert(policy::fifo(graph.indices.rows@, 0).2[1] == 1);
        assert(policy::fifo(graph.indices.rows@, 0).2[2] == 2);
    }
    assert(propagation.rows.len() == 3);
    assert(propagation.rows[0].node.spec_bytes() == "".spec_bytes());
    assert(propagation.rows[1].node.spec_bytes() == "a".spec_bytes());
    assert(propagation.rows[2].node.spec_bytes() == "b".spec_bytes());
    assert(propagation.rows[0].outgoing.len() == 3);
    assert(propagation.rows[1].outgoing.len() == 1);
    assert(propagation.rows[2].outgoing.len() == 2);
    assert(propagation.rows[1].outgoing[0].key() == longer.key());
    assert(policy::predecessor_keys(propagation.predecessors.view()).to_set()
        =~= set![("".spec_bytes(), None::<policy::EdgeKey>),
            ("a".spec_bytes(), Some(first.key())), ("b".spec_bytes(), Some(direct.key()))]);
    let isolated = policy::propagate(&graph, graph.indices.roots[1]);
    assert(isolated.rows.len() == 1);
    assert(isolated.rows[0].node.spec_bytes() == "z".spec_bytes());
    assert(isolated.rows[0].outgoing.len() == 0);
    assert(policy::predecessor_keys(isolated.predecessors.view()).to_set()
        =~= set![("z".spec_bytes(), None::<policy::EdgeKey>)]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cause_set_preserves_empty_new_duplicate_and_clone_membership() {
    proof { predecessor_ascii_order(); }
    let mut causes = policy::CauseSet::default();
    let len = causes.len();
    let first = causes.first();
    assert(len == 0);
    assert(first.is_none());
    let missing = causes.contains("a");
    assert(!missing);
    let added = causes.insert("a");
    let len = causes.len();
    assert(added && len == 1);
    let present = causes.contains("a");
    assert(present);
    let first = causes.first();
    let first = first.unwrap();
    assert(policy::cause_name(*first) == "a".spec_bytes());
    let same_bytes = "a".to_owned();
    let ghost before = causes.view();
    let duplicate = causes.insert(same_bytes.as_str());
    let len = causes.len();
    assert(!duplicate && len == 1 && causes.view() == before);
    let added = causes.insert("");
    let len = causes.len();
    assert(added && len == 2);
    let ghost original = causes.keys();
    let mut copy = causes.clone();
    assert(copy.keys() == original);
    let added = copy.insert("z");
    let copy_len = copy.len();
    let original_len = causes.len();
    assert(added && copy_len == 3);
    assert(causes.keys() == original && original_len == 2);
    let absent = causes.contains("z");
    let present = copy.contains("z");
    assert(!absent && present);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cause_set_normalizes_unordered_unicode_nul_and_repeated_input() {
    let names = vec!["根\0".to_owned(), "".to_owned(), "é".to_owned(),
        "根\0".to_owned(), "a\0".to_owned()];
    let causes = policy::CauseSet::from_names(&names);
    proof {
        reveal(policy::cause_keys);
        assert(policy::cause_keys(names@) =~= seq!["根\0".spec_bytes(), "".spec_bytes(),
            "é".spec_bytes(), "根\0".spec_bytes(), "a\0".spec_bytes()]);
        assert(causes.keys().to_set() =~= set!["根\0".spec_bytes(), "".spec_bytes(),
            "é".spec_bytes(), "a\0".spec_bytes()]);
    }
    let present = causes.contains("根\0");
    assert(present);
    let copy = causes.clone();
    assert(copy.keys() == causes.keys());
    let entries = copy.entries();
    assert(policy::ordered_causes(entries@));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn seed_propagation_stream_keeps_every_position_and_all_seed_fields() {
    let edges: Vec<policy::UnionEdge> = vec![];
    let seeds = vec![seed("same", "根\0", "first", "one"),
        seed("same", "", "second", "two"), seed("same", "根\0", "first", "one")];
    let topology = policy::seed_topology(&edges, &seeds);
    let mut stream = policy::SeedPropagations::new(&topology, &seeds);
    assert(stream.cursor() == 0);
    let first = stream.next().unwrap();
    assert(stream.cursor() == 1);
    assert(first.seed.id@ == "same"@ && first.seed.node@ == "根\0"@);
    assert(first.seed.reference@ == "first"@ && first.seed.reason@ == "one"@);
    assert(policy::seed_propagation_matches(first, &topology, seeds@, 0));
    let second = stream.next().unwrap();
    assert(stream.cursor() == 2);
    assert(second.seed.id@ == "same"@ && second.seed.node@ == ""@);
    assert(second.seed.reference@ == "second"@ && second.seed.reason@ == "two"@);
    assert(policy::seed_propagation_matches(second, &topology, seeds@, 1));
    let third = stream.next().unwrap();
    assert(stream.cursor() == 3);
    assert(third.seed.key() == first.seed.key());
    assert(policy::seed_propagation_matches(third, &topology, seeds@, 2));
    let end = stream.next();
    assert(end.is_none() && stream.cursor() == 3);
    let stable_end = stream.next();
    assert(stable_end.is_none() && stream.cursor() == 3);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn empty_seed_stream_stays_finished_and_mismatched_root_counts_are_inadmissible() {
    let edges: Vec<policy::UnionEdge> = vec![];
    let seeds: Vec<policy::Seed> = vec![];
    let topology = policy::seed_topology(&edges, &seeds);
    let mut stream = policy::SeedPropagations::new(&topology, &seeds);
    let end = stream.next();
    assert(end.is_none() && stream.cursor() == 0);
    let end_again = stream.next();
    assert(end_again.is_none() && stream.cursor() == 0);
    let other_seeds = vec![seed("other", "root", "ref", "reason")];
    assert(!policy::seed_topology_matches(&topology, other_seeds@));
    let other_topology = policy::seed_topology(&edges, &other_seeds);
    assert(!policy::seed_topology_matches(&other_topology, seeds@));
}

fn traversed(from: &str, kind: policy::EdgeKind, to: &str, cause: &str) -> (out: policy::TraversedEdge)
    ensures out.edge.key() == (from.spec_bytes(), kind.rank_spec(), to.spec_bytes()),
        out.seeds.keys().to_set() == Set::<Seq<u8>>::empty().insert(cause.spec_bytes()),
{
    let mut seeds = policy::CauseSet::default();
    seeds.insert(cause);
    policy::TraversedEdge { edge: edge(from, kind, to), seeds }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn report_witnesses_keep_the_matching_kind_target_and_input_order() {
    use policy::EdgeKind::*;
    proof {
        reveal_strlit("a"); reveal_strlit("aa");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("aa"@);
        assert("a".spec_bytes().len() == 1 && "aa".spec_bytes().len() == 2);
    }
    let rows = vec![
        traversed("last", TestExecution, "a", "p"),
        traversed("judge", JudgeTrigger, "a", "p"),
        traversed("other", TestExecution, "aa", "p"),
        traversed("first", TestExecution, "a", "q"),
    ];
    let tests = policy::target_edges(&rows, TestExecution, "a");
    let judges = policy::target_edges(&rows, JudgeTrigger, "a");
    let none = policy::target_edges(&rows, Compile, "a");
    proof { reveal_with_fuel(policy::matching_edges, 5); }
    expect(tests.len() == 2);
    expect(tests[0] == rows[0].edge && tests[1] == rows[3].edge);
    expect(judges.len() == 1 && judges[0] == rows[1].edge);
    expect(none.len() == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selection_rejects_every_nonexecution_kind_and_empty_inventory() {
    let empty: Vec<policy::TraversedEdge> = vec![];
    let no_targets = policy::selected_test_targets(&empty);
    proof {
        reveal_with_fuel(policy::selected_target_keys, 6);
        assert(policy::selected_target_keys(empty@) == Set::<Seq<u8>>::empty());
        empty_target_keys_mean_no_names(no_targets@);
    }
    assert(no_targets.len() == 0);
    let rows = vec![
        traversed("test:source", policy::EdgeKind::Compile, "test:t", "cause"),
        traversed("test:source", policy::EdgeKind::BuildInput, "test:t", "cause"),
        traversed("test:source", policy::EdgeKind::RuntimeInput, "test:t", "cause"),
        traversed("test:source", policy::EdgeKind::JudgeTrigger, "test:t", "cause"),
    ];
    let targets = policy::selected_test_targets(&rows);
    proof {
        reveal_with_fuel(policy::selected_target_keys, 6);
        assert(policy::selected_target_keys(rows@) == Set::<Seq<u8>>::empty());
        empty_target_keys_mean_no_names(targets@);
    }
    assert(targets.len() == 0);
}

proof fn empty_target_keys_mean_no_names(names: Seq<String>)
    requires policy::cause_keys(names).to_set() == Set::<Seq<u8>>::empty(),
    ensures names.len() == 0,
{
    reveal(policy::cause_keys);
    let keys = policy::cause_keys(names);
    assert(keys.len() == names.len());
    if names.len() > 0 {
        assert(keys.to_set().contains(keys[0]));
    }
}

proof fn selected_prefix_step(rows: Seq<policy::TraversedEdge>, at: int)
    requires 0 <= at < rows.len(),
    ensures policy::selected_target_keys(rows.take(at + 1)) ==
        if rows[at].edge.kind == policy::EdgeKind::TestExecution {
            policy::selected_target_keys(rows.take(at)).insert(rows[at].edge.to_bytes())
        } else { policy::selected_target_keys(rows.take(at)) },
{
    reveal(policy::selected_target_keys);
    assert(rows.take(at + 1).drop_last() =~= rows.take(at));
    assert(rows.take(at + 1).last() == rows[at]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selection_is_sorted_unique_and_keeps_complete_unicode_nul_targets() {
    let original = traversed("source\0", policy::EdgeKind::TestExecution, "根\0", "原因\0");
    let copied = original.clone();
    assert(copied.edge.key() == original.edge.key());
    assert(copied.seeds.keys() == original.seeds.keys());
    let rows = vec![original,
        traversed("other", policy::EdgeKind::TestExecution, "z", ""),
        traversed("other", policy::EdgeKind::TestExecution, "", "unrelated"),
        traversed("other", policy::EdgeKind::TestExecution, "é", "cause"),
        copied,
        traversed("test:ignored", policy::EdgeKind::Compile, "not-selected", "cause"),
    ];
    let targets = policy::selected_test_targets(&rows);
    proof {
        assert(policy::selected_target_keys(rows@.take(0)) == Set::<Seq<u8>>::empty()) by {
            reveal(policy::selected_target_keys);
        }
        selected_prefix_step(rows@, 0);
        selected_prefix_step(rows@, 1);
        selected_prefix_step(rows@, 2);
        selected_prefix_step(rows@, 3);
        selected_prefix_step(rows@, 4);
        selected_prefix_step(rows@, 5);
        assert(rows@.take(6) =~= rows@);
    }
    assert(policy::cause_keys(targets@).to_set() == Set::<Seq<u8>>::empty()
        .insert("".spec_bytes()).insert("z".spec_bytes())
        .insert("é".spec_bytes()).insert("根\0".spec_bytes()));
    assert(policy::ordered_causes(targets@));
}

fn seed(id: &str, node: &str, reference: &str, reason: &str) -> (out: policy::Seed)
    ensures out.key() == (id.spec_bytes(), node.spec_bytes(), reference.spec_bytes(), reason.spec_bytes()),
        out.id@ == id@, out.node@ == node@, out.reference@ == reference@, out.reason@ == reason@,
{
    policy::Seed { id: id.to_owned(), node: node.to_owned(),
        reference: reference.to_owned(), reason: reason.to_owned() }
}

fn seed_before(a: &policy::Seed, b: &policy::Seed)
    requires a.less(b), !a.same(b),
{
    use core::cmp::Ordering;
    proof { policy::seed_order_laws(a, b, b); }
    let forward = a.cmp(b);
    let reverse = b.cmp(a);
    let partial = a.partial_cmp(b);
    let equal = a == b;
    assert(forward == Ordering::Less && reverse == Ordering::Greater);
    assert(partial == Some(Ordering::Less));
    assert(!equal);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn seed_id_lookup_uses_only_complete_ids_and_preserves_all_borrowed_fields() {
    proof {
        reveal_strlit(""); reveal_strlit("root\0尾"); reveal_strlit("根é"); reveal_strlit("last");
        reveal_strlit("missing"); reveal_strlit("root"); reveal_strlit("root\0");
        reveal_strlit("root\0尾x"); reveal_strlit("LAST"); reveal_strlit("根e\u{301}");
        reveal_strlit("第三节点"); reveal_strlit("第二引用"); reveal_strlit("末原因");
    }
    let empty: Vec<policy::Seed> = vec![];
    let missing = policy::seed_by_id(&empty, "");
    assert(missing.is_none());
    let values = vec![
        seed("", "空节点", "空引用\0", "空原因"),
        seed("root\0尾", "第二节点\0", "第二引用", "第二原因\0"),
        seed("根é", "第三节点", "第三引用\0", "第三原因"),
        seed("last", "末节点", "末引用", "末原因"),
    ];
    let first = policy::seed_by_id(&values, "").unwrap();
    assert(first.key() == values@[0].key());
    let middle = policy::seed_by_id(&values, "root\0尾").unwrap();
    assert(middle.key() == values@[1].key());
    let unicode = policy::seed_by_id(&values, "根é").unwrap();
    assert(unicode.key() == values@[2].key());
    let last = policy::seed_by_id(&values, "last").unwrap();
    assert(last.key() == values@[3].key());
    let absent = policy::seed_by_id(&values, "missing");
    assert(absent.is_none());
    let prefix = policy::seed_by_id(&values, "root");
    assert(prefix.is_none());
    let shorter = policy::seed_by_id(&values, "root\0");
    assert(shorter.is_none());
    let longer = policy::seed_by_id(&values, "root\0尾x");
    assert(longer.is_none());
    let case = policy::seed_by_id(&values, "LAST");
    assert(case.is_none());
    let normalized = policy::seed_by_id(&values, "根e\u{301}");
    assert(normalized.is_none());
    let node = policy::seed_by_id(&values, "第三节点");
    assert(node.is_none());
    let reference = policy::seed_by_id(&values, "第二引用");
    assert(reference.is_none());
    let reason = policy::seed_by_id(&values, "末原因");
    assert(reason.is_none());
}

/// 任意完整 ID，包括空、Unicode 和 NUL；重复 ID 保留原有首项语义。
#[cfg_attr(not(verus_keep_ghost), allow(dead_code))]
fn duplicate_seed_id_lookup_returns_the_first_original_record(id: &str) {
    let values = vec![
        seed(id, "首节点\0", "首引用", "首原因\0"),
        seed(id, "后节点", "后引用\0", "后原因"),
        seed(id, "末节点", "末引用", "末原因"),
    ];
    let found = policy::seed_by_id(&values, id).unwrap();
    assert(found.key() == values@[0].key());
    assert(found.node@ == "首节点\0"@);
    assert(found.reference@ == "首引用"@);
    assert(found.reason@ == "首原因\0"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn duplicate_seed_id_boundaries_include_empty_unicode_and_nul() {
    duplicate_seed_id_lookup_returns_the_first_original_record("");
    duplicate_seed_id_lookup_returns_the_first_original_record("重复原因\0é");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn seed_order_uses_complete_id_node_reference_reason_in_that_order() {
    proof {
        reveal_strlit(""); reveal_strlit("a"); reveal_strlit("z"); reveal_strlit("a\0");
        vstd::utf8::is_ascii_chars_encode_utf8("a"@);
        vstd::utf8::is_ascii_chars_encode_utf8("z"@);
        vstd::utf8::is_ascii_chars_encode_utf8("a\0"@);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
        assert("".spec_bytes() == Seq::<u8>::empty());
        assert("a".spec_bytes() == seq![97u8]);
        assert("z".spec_bytes() == seq![122u8]);
        assert("a\0".spec_bytes() == seq![97u8, 0]);
        assert(policy::byte_prefix("".spec_bytes(), "a".spec_bytes(), 0));
        assert(policy::byte_lt("".spec_bytes(), "a".spec_bytes()));
        assert(policy::byte_prefix("a".spec_bytes(), "a\0".spec_bytes(), 1));
        assert(policy::byte_lt("a".spec_bytes(), "a\0".spec_bytes()));
    }
    let low = seed("", "z", "z", "z");
    let high = seed("a", "", "", "");
    seed_before(&low, &high);
    let low = seed("a", "", "z", "z");
    let high = seed("a", "a", "", "");
    seed_before(&low, &high);
    let low = seed("a", "a", "", "z");
    let high = seed("a", "a", "a", "");
    seed_before(&low, &high);
    let low = seed("a", "a", "a", "a");
    let high = seed("a", "a", "a", "a\0");
    seed_before(&low, &high);
    let cloned = high.clone();
    assert(cloned.key() == high.key());
    let equal = cloned == high;
    let order = cloned.cmp(&high);
    assert(equal && order == core::cmp::Ordering::Equal);
    let kind = policy::EdgeKind::TestExecution;
    let cloned_kind = kind.clone();
    assert(cloned_kind == kind);
}

fn insert_seed_key(values: &mut std::collections::BTreeSet<policy::Seed>, key: &policy::Seed)
    requires vstd::std_specs::btree::btree_set_inv(old(values)),
        forall|other: policy::Seed| old(values)@.contains(other) && (#[trigger] other.key()) == key.key() ==> other == *key,
    ensures vstd::std_specs::btree::btree_set_inv(final(values)), final(values)@ == old(values)@.insert(*key),
{
    proof { policy::seed_obeys_cmp(); }
    let ghost previous = values@;
    let inserted = values.insert(key.clone());
    proof {
        use vstd::std_specs::cmp::OrdSpec;
        if !inserted {
            let k = choose|k: policy::Seed| previous.contains(k) && key.cmp_spec(&k) is Equal;
            assert(k.key() == key.key());
            assert(previous.insert(*key) =~= previous);
        }
    }
}

fn check_seed_member(values: &std::collections::BTreeSet<policy::Seed>, key: &policy::Seed)
    requires vstd::std_specs::btree::btree_set_inv(values), values@.contains(*key),
{
    proof {
        use vstd::std_specs::cmp::OrdSpec;
        policy::seed_obeys_cmp();
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        assert(key.cmp_spec(key) is Equal);
    }
    let present = values.contains(key);
    assert(present);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn seed_btree_membership_distinguishes_the_last_field_and_repeated_values() {
    let a = seed("same", "根\0", "ref", "");
    let b = seed("same", "根\0", "ref", "\0");
    let c = seed("same", "根\0", "ref", "\0x");
    proof {
        reveal_strlit(""); reveal_strlit("\0"); reveal_strlit("\0x");
        vstd::utf8::is_ascii_chars_encode_utf8("\0"@);
        vstd::utf8::is_ascii_chars_encode_utf8("\0x"@);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
        assert(a.key().3 != b.key().3 && a.key().3 != c.key().3 && b.key().3 != c.key().3);
    }
    check_repeated_seed_insertions(&a, &b, &c);
}

fn check_repeated_seed_insertions(a: &policy::Seed, b: &policy::Seed, c: &policy::Seed)
    requires a.key() != b.key(), b.key() != c.key(), c.key() != a.key(),
{
    use std::collections::BTreeSet;
    let mut values: BTreeSet<policy::Seed> = BTreeSet::new();
    insert_seed_key(&mut values, c);
    insert_seed_key(&mut values, a);
    insert_seed_key(&mut values, b);
    insert_seed_key(&mut values, a);
    assert(values@ == Set::<policy::Seed>::empty().insert(*c).insert(*a).insert(*b));
    proof {
        broadcast use vstd::set::lemma_set_empty_len;
        vstd::set::lemma_set_insert_len(Set::empty(), *c);
        vstd::set::lemma_set_insert_len(set![*c], *a);
        vstd::set::lemma_set_insert_len(set![*c, *a], *b);
        policy::seed_obeys_cmp();
        broadcast use vstd::std_specs::btree::axiom_key_obeys_cmp_spec_meaning;
        vstd::std_specs::btree::axiom_spec_btree_set_len(&values);
    }
    assert(values.len() == 3);
    check_seed_member(&values, a);
    check_seed_member(&values, b);
    check_seed_member(&values, c);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn seed_roots_and_topology_preserve_actual_nodes_and_duplicate_positions() {
    let empty: Vec<policy::Seed> = vec![];
    let roots = policy::seed_roots(&empty);
    assert(roots.len() == 0);
    let edges: Vec<policy::UnionEdge> = vec![];
    assert(policy::endpoint_names(edges@) =~= Set::<Seq<u8>>::empty());
    assert(policy::seed_node_names(empty@) =~= Set::<Seq<u8>>::empty());
    assert((policy::endpoint_names(edges@) + policy::seed_node_names(empty@)) =~= Set::<Seq<u8>>::empty());
    let graph = policy::seed_topology(&edges, &empty);
    assert(graph.names.len() == 0 && graph.indices.roots.len() == 0);
    let first = seed("id differs", "", "reference differs", "reason differs");
    let next = seed("another id", "根\0", "another reference", "another reason");
    let seeds = vec![first.clone(), next, first];
    let roots = policy::seed_roots(&seeds);
    assert(roots.len() == 3);
    assert(roots@[0].spec_bytes() == "".spec_bytes());
    assert(roots@[1].spec_bytes() == "根\0".spec_bytes());
    assert(roots@[2].spec_bytes() == "".spec_bytes());
    let graph = policy::seed_topology(&edges, &seeds);
    assert(graph.indices.roots.len() == 3);
    assert(graph.names@[graph.indices.roots@[0] as int].spec_bytes() == "".spec_bytes());
    assert(graph.names@[graph.indices.roots@[1] as int].spec_bytes() == "根\0".spec_bytes());
    assert(graph.names@[graph.indices.roots@[2] as int].spec_bytes() == "".spec_bytes());
}

fn predecessor(node: &str, parent: Option<policy::Edge>) -> (out: policy::Predecessor)
    ensures out.name() == node.spec_bytes(), out.parent == parent,
{
    policy::Predecessor { node: node.to_owned(), parent }
}

proof fn predecessor_ascii_order()
    ensures policy::byte_lt("".spec_bytes(), "a".spec_bytes()),
        policy::byte_lt("".spec_bytes(), "b".spec_bytes()),
        policy::byte_lt("a".spec_bytes(), "b".spec_bytes()),
        "a".spec_bytes() == seq![97u8], "b".spec_bytes() == seq![98u8],
        "z".spec_bytes() == seq![122u8], "".spec_bytes() == Seq::<u8>::empty(),
{
    reveal_strlit(""); reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("z");
    vstd::utf8::is_ascii_chars_encode_utf8("a"@);
    vstd::utf8::is_ascii_chars_encode_utf8("b"@);
    vstd::utf8::is_ascii_chars_encode_utf8("z"@);
    reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    assert(policy::byte_prefix("a".spec_bytes(), "b".spec_bytes(), 0));
    assert(policy::byte_prefix("".spec_bytes(), "a".spec_bytes(), 0));
    assert(policy::byte_prefix("".spec_bytes(), "b".spec_bytes(), 0));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn predecessor_tree_preserves_empty_unicode_root_and_missing_boundaries() {
    let rows: Vec<policy::Predecessor> = vec![];
    let tree = policy::PredecessorTree::new(rows).unwrap();
    proof { reveal(policy::predecessor_chain); }
    let missing = tree.witness("");
    assert(missing.is_none());
    let rows = vec![predecessor("根\0", None)];
    let tree = policy::PredecessorTree::new(rows).unwrap();
    proof {
        policy::predecessor_unique(tree.view(), "根\0".spec_bytes(), 0);
        reveal(policy::predecessor_chain);
    }
    let root = tree.witness("根\0");
    assert(root.is_some() && root.unwrap().len() == 0);
    let cloned = tree.clone();
    let root = cloned.witness("根\0");
    assert(root.is_some() && root.unwrap().len() == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn predecessor_tree_returns_exact_root_to_target_order_and_edge_kinds() {
    proof { predecessor_ascii_order(); }
    let first = edge("", policy::EdgeKind::Compile, "a");
    let last = edge("a", policy::EdgeKind::TestExecution, "b");
    let rows = vec![predecessor("", None), predecessor("a", Some(first.clone())), predecessor("b", Some(last.clone()))];
    assert(policy::ordered_predecessors(rows@));
    let tree = policy::PredecessorTree::new(rows).unwrap();
    proof {
        policy::predecessor_unique(tree.view(), "".spec_bytes(), 0);
        policy::predecessor_unique(tree.view(), "a".spec_bytes(), 1);
        policy::predecessor_unique(tree.view(), "b".spec_bytes(), 2);
        reveal_with_fuel(policy::predecessor_chain, 4);
    }
    let path = tree.witness("b").unwrap();
    assert(path.len() == 2);
    assert(path@[0].key() == first.key() && path@[1].key() == last.key());
    assert(policy::predecessor_path(tree.view(), "b".spec_bytes(), policy::owned_edge_keys(path@)));
    let prefix = tree.witness("a").unwrap();
    assert(prefix.len() == 1 && prefix@[0].key() == first.key());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn predecessor_tree_rejects_unsorted_and_independently_allocated_duplicate_names() {
    proof { predecessor_ascii_order(); }
    let rows = vec![predecessor("b", None), predecessor("a", None)];
    assert(!policy::ordered_predecessors(rows@));
    let rejected = policy::PredecessorTree::new(rows);
    assert(rejected.is_none());
    let rows = vec![predecessor("a", None), predecessor("a", None)];
    assert(!policy::ordered_predecessors(rows@));
    let rejected = policy::PredecessorTree::new(rows);
    assert(rejected.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn predecessor_tree_rejects_cycles_and_self_loops_with_a_finite_budget() {
    proof { predecessor_ascii_order(); }
    let forward = edge("a", policy::EdgeKind::Compile, "b");
    let backward = edge("b", policy::EdgeKind::RuntimeInput, "a");
    let rows = vec![predecessor("a", Some(backward)), predecessor("b", Some(forward))];
    let tree = policy::PredecessorTree::new(rows).unwrap();
    proof {
        policy::predecessor_unique(tree.view(), "a".spec_bytes(), 0);
        policy::predecessor_unique(tree.view(), "b".spec_bytes(), 1);
        reveal_with_fuel(policy::predecessor_chain, 4);
    }
    let rejected = tree.witness("a");
    assert(rejected.is_none());
    let rejected = tree.witness("b");
    assert(rejected.is_none());
    let rows = vec![predecessor("a", Some(edge("a", policy::EdgeKind::Compile, "a")))];
    let tree = policy::PredecessorTree::new(rows).unwrap();
    proof {
        policy::predecessor_unique(tree.view(), "a".spec_bytes(), 0);
        reveal_with_fuel(policy::predecessor_chain, 3);
    }
    let rejected = tree.witness("a");
    assert(rejected.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn predecessor_tree_rejects_a_missing_parent_and_a_mismatched_target() {
    proof { predecessor_ascii_order(); }
    let rows = vec![predecessor("b", Some(edge("a", policy::EdgeKind::Compile, "b")))];
    let tree = policy::PredecessorTree::new(rows).unwrap();
    proof {
        policy::predecessor_unique(tree.view(), "b".spec_bytes(), 0);
        reveal_with_fuel(policy::predecessor_chain, 3);
    }
    let rejected = tree.witness("b");
    assert(rejected.is_none());
    let rows = vec![predecessor("a", None), predecessor("b", Some(edge("a", policy::EdgeKind::Compile, "z")))];
    let tree = policy::PredecessorTree::new(rows).unwrap();
    proof {
        policy::predecessor_unique(tree.view(), "b".spec_bytes(), 1);
        reveal_with_fuel(policy::predecessor_chain, 3);
    }
    let rejected = tree.witness("b");
    assert(rejected.is_none());
    let missing = tree.witness("z");
    assert(missing.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn sparse_predecessors_keep_exact_reached_nodes_and_typed_search_slots() {
    broadcast use policy::searched_predecessors_membership;
    proof { predecessor_ascii_order(); }
    let first = edge("", policy::EdgeKind::Compile, "a");
    let parallel = edge("", policy::EdgeKind::TestExecution, "a");
    let names = vec!["", "a", "b"];
    let edges = vec![vec![&first, &parallel], vec![], vec![]];
    let search = policy::Search { distances: vec![0, 1, 3], parents: vec![None, Some((0, 1)), None], order: vec![0, 1] };
    let tree = policy::predecessors_from_search(&names, &edges, &search);
    assert(policy::predecessor_keys(tree.view()).to_set() =~=
        set![("".spec_bytes(), None::<policy::EdgeKey>), ("a".spec_bytes(), Some(parallel.key()))]);
    assert(policy::ordered_predecessors(tree.view()));
    let entries = tree.entries();
    assert forall|i: int| 0 <= i < entries.len() implies (#[trigger] entries@[i]).name() != "b".spec_bytes() by {
        assert(policy::predecessor_keys(entries@).to_set().contains(policy::predecessor_keys(entries@)[i]));
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn empty_outgoing_preserves_all_existing_causes_and_absence() {
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { reveal(policy::cause_keys); }
    let kept = edge("input", policy::EdgeKind::Compile, "project");
    let absent = edge("input", policy::EdgeKind::RuntimeInput, "project");
    let mut rows = std::collections::BTreeMap::new();
    let names = vec!["old".to_owned(), "older".to_owned()];
    assert(policy::cause_keys(names@) =~= seq!["old".spec_bytes(), "older".spec_bytes()]);
    let causes = policy::CauseSet::from_names(&names);
    proof { policy::edge_obeys_cmp(); }
    rows.insert(kept.clone(), causes);
    assert(rows@.contains_key(kept));
    assert(policy::edge_causes(rows@, kept) =~= set!["old".spec_bytes(), "older".spec_bytes()]);
    let ghost before = rows@;
    proof { add_distinct_edge(Set::empty(), kept); }
    assert(policy::canonical_edges(rows@.dom() + policy::outgoing_members(Seq::<&policy::Edge>::empty())));
    policy::merge_traversed_causes(&mut rows, &[], "new");
    assert(rows@.dom() =~= set![kept]);
    assert(rows@[kept].view() == before[kept].view());
    assert(!rows@.contains_key(absent));
    assert(policy::edge_causes(rows@, kept) =~= set!["old".spec_bytes(), "older".spec_bytes()]);
}

proof fn add_distinct_edge(edges: Set<policy::Edge>, edge: policy::Edge)
    requires policy::canonical_edges(edges), forall|e: policy::Edge| edges.contains(e)
        && (#[trigger] e.key()) == edge.key() ==> e == edge,
    ensures policy::canonical_edges(edges.insert(edge)),
{
    assert forall|a: policy::Edge, b: policy::Edge| edges.insert(edge).contains(a) && edges.insert(edge).contains(b)
        && (#[trigger] a.key()) == (#[trigger] b.key()) implies a == b by {
        if a != edge && b != edge { assert(edges.contains(a) && edges.contains(b)); }
    }
}

proof fn singleton_set<A>(value: A)
    ensures seq![value].to_set() =~= set![value],
{
    Seq::<A>::empty().lemma_push_to_set_commute(value);
    assert(Seq::<A>::empty().to_set() =~= Set::<A>::empty());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn two_propagations_keep_only_their_original_nodes_edges_and_causes() {
    broadcast use {policy::row_edges_membership};
    let shared = edge("a", policy::EdgeKind::TestExecution, "b");
    let outgoing = vec![&shared];
    let empty = Vec::new();
    let first = vec![
        policy::ReachedRow { index: 1, node: "a", outgoing: &outgoing },
        policy::ReachedRow { index: 3, node: "b", outgoing: &empty },
        policy::ReachedRow { index: 1, node: "a", outgoing: &outgoing },
    ];
    let second = vec![policy::ReachedRow { index: 3, node: "b", outgoing: &empty }];
    let mut nodes = std::collections::BTreeMap::new();
    let mut edges = std::collections::BTreeMap::new();
    policy::merge_propagation(&mut nodes, &mut edges, &[], "unused");
    policy::merge_propagation(&mut nodes, &mut edges, &first, "one");
    assert(first@.map_values(|r: policy::ReachedRow| r.index) =~= seq![1usize, 3usize, 1usize]);
    proof {
        Seq::<usize>::empty().lemma_push_to_set_commute(1);
        seq![1usize].lemma_push_to_set_commute(3);
        seq![1usize, 3usize].lemma_push_to_set_commute(1);
        singleton_set(3usize);
        singleton_set(shared);
    }
    assert(outgoing@.map_values(|e: &policy::Edge| *e) =~= seq![shared]);
    assert(policy::outgoing_members(outgoing@) =~= set![shared]);
    assert(policy::outgoing_members(empty@) =~= Set::<policy::Edge>::empty());
    assert forall|key: policy::Edge| policy::row_edges(first@).contains(key) == (key == shared) by {
        if policy::row_edges(first@).contains(key) {
            let i = choose|i: int| 0 <= i < first.len()
                && policy::outgoing_members(#[trigger] first@[i].outgoing@).contains(key);
            if i == 0 {} else if i == 1 {} else { assert(i == 2); }
        } else { assert(first@[0].outgoing@ == outgoing@); }
    }
    assert(policy::row_indices(first@) =~= set![1usize, 3usize]);
    assert(policy::row_edges(first@) =~= set![shared]);
    policy::merge_propagation(&mut nodes, &mut edges, &second, "two");
    assert(second@.map_values(|r: policy::ReachedRow| r.index) =~= seq![3usize]);
    assert(policy::row_indices(second@) =~= set![3usize]);
    assert(policy::row_edges(second@) =~= Set::<policy::Edge>::empty());
    assert(nodes@.dom() =~= set![1usize, 3usize]);
    assert(policy::node_causes(nodes@, 1) =~= set!["one".spec_bytes()]);
    assert(policy::node_causes(nodes@, 3) =~= set!["one".spec_bytes(), "two".spec_bytes()]);
    assert(policy::edge_causes(edges@, shared) =~= set!["one".spec_bytes()]);
    #[cfg(not(verus_keep_ghost))]
    {
        assert_eq!(nodes[&1].entries(), &["one"]);
        assert_eq!(nodes[&3].entries(), &["one", "two"]);
        assert_eq!(edges[&shared].entries(), &["one"]);
    }
}

fn merge_fixture(
    rows: &mut std::collections::BTreeMap<policy::Edge, policy::CauseSet>,
    edges: &[&policy::Edge], cause: &str, untouched: &policy::Edge,
)
    requires vstd::std_specs::btree::btree_map_inv(old(rows)),
        policy::canonical_edges(old(rows)@.dom() + policy::outgoing_members(edges@)),
        old(rows)@.contains_key(*untouched), !policy::outgoing_members(edges@).contains(*untouched),
    ensures vstd::std_specs::btree::btree_map_inv(final(rows)),
        final(rows)@.dom() == old(rows)@.dom() + policy::outgoing_members(edges@),
        forall|key: policy::Edge| #[trigger] policy::edge_causes(final(rows)@, key)
            == policy::edge_causes(old(rows)@, key) + if policy::outgoing_members(edges@).contains(key) {
                set![cause.spec_bytes()] } else { Set::empty() },
        final(rows)@[*untouched].view() == old(rows)@[*untouched].view(),
{
    policy::merge_traversed_causes(rows, edges, cause);
}

fn existing_cause_rows(shared: &policy::Edge, untouched: &policy::Edge) -> (rows: std::collections::BTreeMap<policy::Edge, policy::CauseSet>)
    requires shared.key() != untouched.key(),
    ensures vstd::std_specs::btree::btree_map_inv(&rows), rows@.dom() == set![*shared, *untouched],
        policy::edge_causes(rows@,*shared) == set!["old".spec_bytes()],
        policy::edge_causes(rows@,*untouched) == set!["old".spec_bytes()],
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { reveal(policy::cause_keys); }
    let mut rows = std::collections::BTreeMap::new();
    let names = vec!["old".to_owned()];
    assert(policy::cause_keys(names@) =~= seq!["old".spec_bytes()]);
    proof { singleton_set("old".spec_bytes()); }
    assert(policy::cause_keys(names@).to_set() =~= set!["old".spec_bytes()]);
    let old_causes = policy::CauseSet::from_names(&names);
    assert(old_causes.keys().to_set() =~= set!["old".spec_bytes()]);
    let shared_causes = old_causes.clone();
    assert(shared_causes.keys() == old_causes.keys());
    assert(shared_causes.keys().to_set() =~= set!["old".spec_bytes()]);
    proof { policy::edge_obeys_cmp(); }
    rows.insert((*shared).clone(), shared_causes);
    rows.insert((*untouched).clone(), old_causes);
    assert(rows@.dom() =~= set![*shared, *untouched]);
    assert(policy::edge_causes(rows@, *shared) =~= set!["old".spec_bytes()]);
    assert(policy::edge_causes(rows@, *untouched) =~= set!["old".spec_bytes()]);
    rows
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn outgoing_duplicates_merge_ids_without_changing_unrelated_edges() {
    proof {
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("x");
        reveal_strlit("y"); reveal_strlit("z");
    }
    let shared = edge("a", policy::EdgeKind::Compile, "b");
    let added = edge("b", policy::EdgeKind::TestExecution, "test");
    let untouched = edge("x", policy::EdgeKind::RuntimeInput, "y");
    let absent = edge("y", policy::EdgeKind::Compile, "z");
    assert(shared != added && shared != untouched && added != untouched);
    assert(absent != shared && absent != added && absent != untouched);
    proof {
        add_distinct_edge(Set::empty(), shared);
        add_distinct_edge(set![shared], untouched);
        add_distinct_edge(set![shared, untouched], added);
    }
    let mut rows = existing_cause_rows(&shared, &untouched);
    let ghost kept = rows@[untouched].view();
    let outgoing = vec![&shared, &shared, &added, &shared];
    assert(outgoing@.map_values(|e: &policy::Edge| *e) =~= seq![shared, shared, added, shared]);
    assert(policy::outgoing_members(outgoing@) =~= set![shared, added]);
    assert(policy::canonical_edges(rows@.dom() + policy::outgoing_members(outgoing@)));
    merge_fixture(&mut rows, &outgoing, "seed", &untouched);
    assert(rows@.dom() =~= set![shared, added, untouched]);
    assert(policy::edge_causes(rows@, shared) =~= set!["old".spec_bytes(), "seed".spec_bytes()]);
    assert(policy::edge_causes(rows@, added) =~= set!["seed".spec_bytes()]);
    assert(rows@[untouched].view() == kept);
    assert(!rows@.contains_key(absent));
    assert(policy::canonical_edges(rows@.dom() + policy::outgoing_members(outgoing@)));
    merge_fixture(&mut rows, &outgoing, "seed", &untouched);
    assert(policy::edge_causes(rows@, shared) =~= set!["old".spec_bytes(), "seed".spec_bytes()]);
    assert(policy::edge_causes(rows@, added) =~= set!["seed".spec_bytes()]);
    assert(rows@.contains_key(untouched));
    assert(rows@[untouched].view() == kept);
    let subset = vec![&added];
    assert(subset@.map_values(|e: &policy::Edge| *e) =~= seq![added]);
    proof { singleton_set(added); }
    assert(policy::outgoing_members(subset@) =~= set![added]);
    let ghost before_second = rows@;
    assert(policy::canonical_edges(rows@.dom() + policy::outgoing_members(subset@)));
    merge_fixture(&mut rows, &subset, "second", &untouched);
    assert(policy::edge_causes(rows@, added) == policy::edge_causes(before_second, added).insert("second".spec_bytes()));
    assert(policy::edge_causes(rows@, shared) =~= set!["old".spec_bytes(), "seed".spec_bytes()]);
    assert(policy::edge_causes(rows@, added) =~= set!["seed".spec_bytes(), "second".spec_bytes()]);
    assert(rows@[untouched].view() == kept);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn every_typed_edge_keeps_its_own_cause_state() {
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    use policy::EdgeKind::*;
    let compile = edge("same", Compile, "same");
    let build = edge("same", BuildInput, "same");
    let runtime = edge("same", RuntimeInput, "same");
    let test = edge("same", TestExecution, "same");
    let judge = edge("same", JudgeTrigger, "same");
    let mut rows = std::collections::BTreeMap::new();
    let outgoing = vec![&compile, &build, &runtime, &test, &judge];
    assert(outgoing@.map_values(|e: &policy::Edge| *e) =~= seq![compile, build, runtime, test, judge]);
    assert(policy::outgoing_members(outgoing@) =~= set![compile, build, runtime, test, judge]);
    policy::merge_traversed_causes(&mut rows, &outgoing, "all");
    assert(rows@.dom() =~= set![compile, build, runtime, test, judge]);
    assert(policy::edge_causes(rows@, compile) =~= set!["all".spec_bytes()]);
    assert(policy::edge_causes(rows@, build) =~= set!["all".spec_bytes()]);
    assert(policy::edge_causes(rows@, runtime) =~= set!["all".spec_bytes()]);
    assert(policy::edge_causes(rows@, test) =~= set!["all".spec_bytes()]);
    assert(policy::edge_causes(rows@, judge) =~= set!["all".spec_bytes()]);
    let subset = vec![&build, &runtime, &build];
    assert(subset@.map_values(|e: &policy::Edge| *e) =~= seq![build, runtime, build]);
    assert(policy::canonical_edges(rows@.dom() + policy::outgoing_members(subset@)));
    policy::merge_traversed_causes(&mut rows, &subset, "subset");
    assert(policy::edge_causes(rows@, compile) =~= set!["all".spec_bytes()]);
    assert(policy::edge_causes(rows@, build) =~= set!["all".spec_bytes(), "subset".spec_bytes()]);
    assert(policy::edge_causes(rows@, runtime) =~= set!["all".spec_bytes(), "subset".spec_bytes()]);
    assert(policy::edge_causes(rows@, test) =~= set!["all".spec_bytes()]);
    assert(policy::edge_causes(rows@, judge) =~= set!["all".spec_bytes()]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn edge_and_cause_keys_preserve_unicode_nul_case_and_prefixes() {
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal_strlit("é\0"); reveal_strlit("e\u{301}\0");
        reveal_strlit("é"); reveal_strlit("É\0");
        reveal_strlit("target"); reveal_strlit("target\0");
    }
    use policy::EdgeKind::Compile;
    let exact = edge("é\0", Compile, "target");
    let normalized = edge("e\u{301}\0", Compile, "target");
    let shorter = edge("é", Compile, "target");
    let upper = edge("É\0", Compile, "target");
    let other_target = edge("é\0", Compile, "target\0");
    proof {
        vstd::utf8::encode_utf8_decode_utf8(exact.from@);
        vstd::utf8::encode_utf8_decode_utf8(normalized.from@);
        vstd::utf8::encode_utf8_decode_utf8(shorter.from@);
        vstd::utf8::encode_utf8_decode_utf8(upper.from@);
        vstd::utf8::encode_utf8_decode_utf8(exact.to@);
        vstd::utf8::encode_utf8_decode_utf8(other_target.to@);
        let one = set![exact];
        add_distinct_edge(Set::empty(), exact);
        add_distinct_edge(one, normalized);
        add_distinct_edge(one.insert(normalized), shorter);
        add_distinct_edge(one.insert(normalized).insert(shorter), upper);
        add_distinct_edge(one.insert(normalized).insert(shorter).insert(upper), other_target);
    }
    assert(exact != normalized && exact != shorter && exact != upper && exact != other_target);
    let mut rows = std::collections::BTreeMap::new();
    let outgoing = vec![&exact, &normalized, &shorter, &upper, &other_target];
    assert(outgoing@.map_values(|e: &policy::Edge| *e) =~= seq![exact, normalized, shorter, upper, other_target]);
    assert(policy::outgoing_members(outgoing@) =~= set![exact, normalized, shorter, upper, other_target]);
    assert(policy::canonical_edges(rows@.dom() + policy::outgoing_members(outgoing@)));
    policy::merge_traversed_causes(&mut rows, &outgoing, "");
    let subset = vec![&exact];
    assert(subset@.map_values(|e: &policy::Edge| *e) =~= seq![exact]);
    proof { singleton_set(exact); }
    assert(policy::outgoing_members(subset@) =~= set![exact]);
    assert(policy::canonical_edges(rows@.dom() + policy::outgoing_members(subset@)));
    policy::merge_traversed_causes(&mut rows, &subset, "起点\0");
    assert(policy::edge_causes(rows@, exact) =~= set!["".spec_bytes(), "起点\0".spec_bytes()]);
    assert(policy::canonical_edges(rows@.dom() + policy::outgoing_members(subset@)));
    policy::merge_traversed_causes(&mut rows, &subset, "起点");
    assert(rows@.dom() =~= set![exact, normalized, shorter, upper, other_target]);
    assert(policy::edge_causes(rows@, exact)
        =~= set!["".spec_bytes(), "起点\0".spec_bytes(), "起点".spec_bytes()]);
    assert(policy::edge_causes(rows@, normalized) =~= set!["".spec_bytes()]);
    assert(policy::edge_causes(rows@, shorter) =~= set!["".spec_bytes()]);
    assert(policy::edge_causes(rows@, upper) =~= set!["".spec_bytes()]);
    assert(policy::edge_causes(rows@, other_target) =~= set!["".spec_bytes()]);
}

/// 在局部引理中展开样本编码，使用方只消费明确的字节与顺序事实。
proof fn abc_byte_order()
    ensures "a".spec_bytes() == seq![97u8], "b".spec_bytes() == seq![98u8],
        "c".spec_bytes() == seq![99u8],
        policy::byte_lt("a".spec_bytes(), "b".spec_bytes()),
        policy::byte_lt("a".spec_bytes(), "c".spec_bytes()),
        policy::byte_lt("b".spec_bytes(), "c".spec_bytes()),
{
    reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("c");
    vstd::utf8::is_ascii_chars_encode_utf8("a"@);
    vstd::utf8::is_ascii_chars_encode_utf8("b"@);
    vstd::utf8::is_ascii_chars_encode_utf8("c"@);
    reveal_with_fuel(vstd::utf8::encode_utf8, 3);
    assert(policy::byte_prefix("a".spec_bytes(), "b".spec_bytes(), 0));
    assert(policy::byte_prefix("a".spec_bytes(), "c".spec_bytes(), 0));
    assert(policy::byte_prefix("b".spec_bytes(), "c".spec_bytes(), 0));
}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registered_nodes_use_the_verified_graph_roles() {
    use policy::{EdgeKind, EndpointRole as Role, NodeKind as Node};
    let nodes = [
        (Node::File, Role::File),
        (Node::Project, Role::Project),
        (Node::Script, Role::Script),
        (Node::Input, Role::Resource),
        (Node::Test, Role::Test),
        (Node::Judge, Role::Judge),
        (Node::Tool, Role::Resource),
        (Node::Environment, Role::Resource),
        (Node::Operation, Role::Operation),
    ];
    for kind in [
        EdgeKind::Compile,
        EdgeKind::BuildInput,
        EdgeKind::RuntimeInput,
        EdgeKind::TestExecution,
        EdgeKind::JudgeTrigger,
    ] {
        for (from, source) in nodes {
            for (to, target) in nodes {
                assert_eq!(
                    policy::valid_types(kind, from, to),
                    policy::valid_node_roles(kind, source, target)
                );
            }
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn scoped_unit_binds_disconnected_declarations_and_preserves_reached_witnesses() {
    use chrono_judge_filemap::{produce, scope_impact};
    use support::delta;
    let run = |base, candidate, changes: &[chrono_judge_filemap::Delta]| {
        produce(
            &support::views(base, candidate),
            changes,
            support_classification::reply(
                &changes
                    .iter()
                    .map(|row| row.path.as_str())
                    .collect::<Vec<_>>(),
            ),
        )
    };

    let (original, findings) = run("standard", "standard", &[delta("src.bin")]);
    assert!(findings.is_empty());
    use sha2::{Digest, Sha256};
    let digest = |i: &chrono_judge_filemap::Impact| {
        let bytes = serde_json::to_vec(&(&i.records, &i.nodes, &i.edges)).unwrap();
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };
    let full_digest = digest(&original);
    let mut scoped = original.clone();
    scope_impact(&mut scoped).unwrap();
    assert_eq!(scoped.inventory_sha256.as_ref().unwrap(), &full_digest);
    assert_ne!(digest(&scoped), full_digest);
    for name in original.nodes.keys() {
        assert_eq!(
            scoped.nodes.contains_key(name),
            original.closure.reached.contains_key(name)
        );
    }
    let expected_edges: Vec<_> = original
        .edges
        .iter()
        .filter(|row| original.closure.reached.contains_key(&row.edge.from))
        .collect();
    assert_eq!(
        serde_json::to_value(&scoped.edges).unwrap(),
        serde_json::to_value(expected_edges).unwrap()
    );
    for (name, pair) in &original.records {
        let reached = [&pair.base, &pair.candidate]
            .into_iter()
            .flatten()
            .any(|r| {
                r.targets
                    .iter()
                    .any(|name| original.closure.reached.contains_key(name))
            });
        assert_eq!(
            scoped.records.contains_key(name),
            reached || original.changes.iter().any(|c| &c.record == name)
        );
    }
    assert_eq!(scoped.inventory_sha256.as_ref().unwrap().len(), 64);
    assert_eq!(scoped.tests, original.tests);
    assert!(scoped.nodes.contains_key("file:src.bin"));
    assert!(scoped.nodes.len() < original.nodes.len());
    assert!(scoped.records.len() < original.records.len());
    assert!(
        scoped
            .records
            .contains_key("/records/filemap/files/src.bin")
    );
    assert_eq!(scoped.edges.len(), scoped.closure.traversed.len());

    let mut altered = original;
    let unrelated = altered
        .nodes
        .keys()
        .find(|node| !scoped.nodes.contains_key(*node))
        .unwrap()
        .clone();
    altered.nodes.remove(&unrelated);
    scope_impact(&mut altered).unwrap();
    assert_ne!(scoped.inventory_sha256, altered.inventory_sha256);

    let (mut migrated, _) = run("standard", "renamed_file", &[]);
    scope_impact(&mut migrated).unwrap();
    for change in &migrated.changes {
        assert!(migrated.records.contains_key(&change.record));
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn registration_view_is_forwarded_only_when_a_successor_needs_this_copy() {
    use chrono_judge_filemap::registration::forward_view;
    use serde_json::json;
    let view = json!({"binding":"a"});
    let prior = json!([{"judge_id":"registration","outputs":{"registration_view":view}}]);
    let bindings = |parents: serde_json::Value| {
        json!({"judges":[
            {"id":"registration","after":[]},
            {"id":"filemap","after":["registration"]},
            {"id":"projects","after":parents},
        ]})
    };
    let shared = bindings(json!(["registration", "filemap"]));
    assert!(!forward_view(Some("filemap"), &prior, &shared, &view));
    for incomplete in [json!({}), json!({"judges":false})] {
        assert!(forward_view(Some("filemap"), &prior, &incomplete, &view));
    }
    assert!(forward_view(
        Some("filemap"),
        &prior,
        &bindings(json!(["filemap"])),
        &view
    ));
    assert!(forward_view(
        Some("filemap"),
        &prior,
        &shared,
        &json!({"binding":"b"})
    ));
    assert!(forward_view(
        Some("filemap"),
        &prior,
        &bindings(json!(false)),
        &view
    ));
    assert!(forward_view(
        Some("filemap"),
        &prior,
        &bindings(json!(["filemap", "registration", null])),
        &view
    ));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn equal_edge_keys_merge_independent_allocations_and_keep_other_keys() {
    use policy::{CauseSet, Edge, EdgeKind};
    use std::collections::BTreeMap;

    let mut reserved_source = String::with_capacity(256);
    reserved_source.push_str("project:source");
    let stored = Edge {
        from: reserved_source,
        kind: EdgeKind::RuntimeInput,
        to: "test:target".to_owned(),
    };
    let incoming = Edge {
        from: "project:source".to_owned(),
        kind: EdgeKind::RuntimeInput,
        to: "test:target".to_owned(),
    };
    let other = Edge {
        from: incoming.from.clone(),
        kind: EdgeKind::BuildInput,
        to: incoming.to.clone(),
    };
    assert_ne!(stored.from.as_ptr(), incoming.from.as_ptr());
    assert_eq!(stored.cmp(&incoming), std::cmp::Ordering::Equal);
    assert_ne!(stored.cmp(&other), std::cmp::Ordering::Equal);
    let mut rows = BTreeMap::new();
    rows.insert(stored, CauseSet::from_names(&["old".to_owned()]));
    rows.insert(other.clone(), CauseSet::from_names(&["other".to_owned()]));
    policy::merge_traversed_causes(&mut rows, &[&incoming, &incoming], "new");

    assert_eq!(rows.len(), 2);
    let (representative, merged) = rows.get_key_value(&incoming).unwrap();
    assert_eq!(representative.cmp(&incoming), std::cmp::Ordering::Equal);
    assert_eq!(merged.entries(), &["new", "old"]);
    assert_eq!(rows[&other].entries(), &["other"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn predecessor_table_keeps_the_first_equal_id_and_the_latest_tree() {
    use policy::{PredecessorId, collect_causes, seed_topology};
    use std::collections::BTreeMap;

    let first_key = PredecessorId("同\0id".to_owned());
    let second_key = PredecessorId("同\0id".to_owned());
    let first_allocation = first_key.0.as_ptr();
    assert_ne!(first_allocation, second_key.0.as_ptr());
    assert_eq!(first_key.cmp(&second_key), std::cmp::Ordering::Equal);
    let mut keys = BTreeMap::new();
    keys.insert(first_key, 1);
    assert_eq!(keys.insert(second_key, 2), Some(1));
    let (stored, value) = keys.first_key_value().unwrap();
    assert_eq!(stored.0.as_ptr(), first_allocation);
    assert_eq!(*value, 2);

    let seeds = [
        seed("同\0id", "first", "a", "cause"),
        seed("同\0id", "last", "b", "cause"),
    ];
    assert_ne!(seeds[0].id.as_ptr(), seeds[1].id.as_ptr());
    let topology = seed_topology(&[], &seeds);
    let causes = collect_causes(&topology, &seeds);
    assert_eq!(causes.predecessors.len(), 1);
    let (id, tree) = causes.predecessors.first_key_value().unwrap();
    assert_eq!(id.0, "同\0id");
    assert!(tree.witness("last").is_some());
    assert!(tree.witness("first").is_none());
}
