//! Typed edge ordering, exact name lookup and indexed FIFO graph traversal.
#[cfg(not(verus_keep_ghost))]
pub use crate::registration::NodeKind;
use core::cmp::Ordering;
#[cfg(verus_keep_ghost)]
pub use registration::NodeKind;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::{Ghost, Seq, int, verus};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub mod adapter_cli;
#[cfg(verus_keep_ghost)]
#[path = "records.rs"]
pub mod adapter_fields;
#[cfg(verus_keep_ghost)]
#[path = "strict_json.rs"]
pub mod adapter_json;
#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
pub mod adapter_output;
#[cfg(verus_keep_ghost)]
#[path = "workflow.rs"]
pub mod adapter_workflow;
#[cfg(verus_keep_ghost)]
pub use self::{
    adapter_fields::{
        FieldDifference, InventoryRule, declares_name, field_difference, inventory_rule,
        matches_declaration, matching_targets, plan_has_claim, target_policy,
    },
    adapter_json::diagnostic,
    adapter_output::{evaluated_status, required_names},
    adapter_workflow::{EdgeReference, RequirementEdges, edge_reference, first_requirement},
};
#[cfg(not(verus_keep_ghost))]
pub use crate::{
    evaluated_status,
    records::{
        FieldDifference, InventoryRule, declares_name, field_difference, inventory_rule,
        matches_declaration, matching_targets, plan_has_claim, target_policy,
    },
    required_names,
    strict_json::diagnostic,
    workflow::{EdgeReference, RequirementEdges, edge_reference, first_requirement},
};

#[cfg(verus_keep_ghost)]
#[path = "runtime.rs"]
mod runtime;
#[cfg(not(verus_keep_ghost))]
pub use crate::runtime::{Output, command_output, complete_frame, terminated, transport_result};
#[cfg(verus_keep_ghost)]
pub use runtime::{Output, command_output, complete_frame, terminated, transport_result};

#[cfg(verus_keep_ghost)]
#[path = "cost_inputs.rs"]
pub mod cost_inputs;
#[cfg(not(verus_keep_ghost))]
pub use crate::cost_inputs;

#[cfg(verus_keep_ghost)]
#[path = "registration.rs"]
mod registration;
#[cfg(verus_keep_ghost)]
#[path = "request.rs"]
mod request;
#[cfg(verus_keep_ghost)]
pub use self::{
    registration::{
        Consumer, ReplyFields, compressed_view, must_forward, reply_commits_match, reply_fields,
        required_registration_view, view_fits,
    },
    request::{collection_request_matches, evaluation_code, finish_evaluation, request_id_matches},
};
#[cfg(not(verus_keep_ghost))]
pub use crate::{
    registration::{
        Consumer, ReplyFields, compressed_view, must_forward, reply_commits_match, reply_fields,
        required_registration_view, view_fits,
    },
    request::{collection_request_matches, evaluation_code, finish_evaluation, request_id_matches},
};

#[path = "registration_trace.rs"]
pub mod registration_trace;

#[path = "registration_environment.rs"]
pub mod registration_environment;

#[path = "finding_origin.rs"]
pub mod finding_origin;

#[path = "workflow_paths.rs"]
pub mod workflow_paths;

#[path = "graph_key.rs"]
mod graph_key;
#[cfg(verus_keep_ghost)]
pub use graph_key::{
    byte_lt, byte_lt_asymmetric, byte_lt_strict, byte_lt_transitive, byte_prefix, byte_trichotomy,
};
pub use graph_key::{compare_bytes, equal_text};

#[cfg(verus_keep_ghost)]
#[path = "classification.rs"]
mod classification;
#[cfg(not(verus_keep_ghost))]
pub use crate::classification::policy as document_policy;
#[cfg(verus_keep_ghost)]
pub use classification::policy as document_policy;

verus! {
pub open spec fn node_role(node: NodeKind) -> EndpointRole {
    match node {
        NodeKind::File => EndpointRole::File,
        NodeKind::Project => EndpointRole::Project,
        NodeKind::Script => EndpointRole::Script,
        NodeKind::Test => EndpointRole::Test,
        NodeKind::Judge => EndpointRole::Judge,
        NodeKind::Operation => EndpointRole::Operation,
        _ => EndpointRole::Resource,
    }
}

pub(crate) fn endpoint_role(node: NodeKind) -> (role: EndpointRole)
    ensures role == node_role(node),
{
    match node {
        NodeKind::File => EndpointRole::File,
        NodeKind::Project => EndpointRole::Project,
        NodeKind::Script => EndpointRole::Script,
        NodeKind::Test => EndpointRole::Test,
        NodeKind::Judge => EndpointRole::Judge,
        NodeKind::Operation => EndpointRole::Operation,
        NodeKind::Input | NodeKind::Tool | NodeKind::Environment => EndpointRole::Resource,
    }
}

/// Keep the public registration-type entry point for Rust callers.
pub fn valid_types(kind: EdgeKind, from: NodeKind, to: NodeKind) -> (ok: bool)
    ensures ok == permitted_types(kind, node_role(from), node_role(to)),
{
    valid_node_roles(kind, endpoint_role(from), endpoint_role(to))
}

pub fn candidate_test(kind: Option<NodeKind>) -> (test: bool)
    ensures test == (kind == Some(NodeKind::Test)),
{
    matches!(kind, Some(NodeKind::Test))
}

/// Classify missing endpoints before checking their registered roles.
pub fn edge_problem(kind: EdgeKind, source: Option<NodeKind>, target: Option<NodeKind>)
    -> (out: Option<finding_origin::EdgeProblem>)
    ensures out == match (source, target) {
        (None, _) => Some(finding_origin::EdgeProblem::MissingSource),
        (_, None) => Some(finding_origin::EdgeProblem::MissingTarget),
        (Some(a), Some(b)) => if permitted_types(kind,node_role(a),node_role(b)) {
            None
        } else { Some(finding_origin::EdgeProblem::InvalidType) },
    },
{
    let valid = match (source,target) {
        (Some(a),Some(b)) => valid_types(kind,a,b),
        _ => false,
    };
    finding_origin::problem(source.is_some(),target.is_some(),valid)
}

/// Only workflow-generated edges may use a trigger present at the other endpoint.
pub fn source_view<T>(local: Option<T>, declared: bool, base: Option<T>, candidate: Option<T>)
    -> (selected: Option<T>)
    ensures selected == if local is Some || declared { local }
        else if base is Some { base } else { candidate },
{
    if local.is_some() || declared { local } else if base.is_some() { base } else { candidate }
}

pub fn keep_record(changed: bool, reached_base: bool, reached_candidate: bool) -> (keep: bool)
    ensures keep == (changed || reached_base || reached_candidate),
{ changed || reached_base || reached_candidate }
}

#[cfg(verus_keep_ghost)]
#[path = "graph.rs"]
mod report_graph;
#[cfg(not(verus_keep_ghost))]
pub use crate::graph::named::named_nodes;
#[cfg(verus_keep_ghost)]
pub use report_graph::named::{named_members, named_nodes, reached_rows};

#[cfg(verus_keep_ghost)]
pub mod indexed_sets {
    use vstd::prelude::*;

    verus! {

    /// Finite image of the selected indices. The membership lemma exposes the
    /// witness used by the graph and source-order proofs below.
    pub open spec fn indexed_keys<K>(end: int, selected: spec_fn(int) -> bool,
        key: spec_fn(int) -> K) -> Set<K>
    {
        Set::range(0, end).filter(selected).map(key)
    }

    pub broadcast proof fn indexed_key_matches<K>(end: int, selected: spec_fn(int) -> bool,
        key: spec_fn(int) -> K, value: K)
        ensures #[trigger] indexed_keys(end, selected, key).contains(value) <==>
            exists|i: int| 0 <= i < end && selected(i) && (#[trigger] key(i)) == value,
    {
        let accepted = Set::range(0, end).filter(selected);
        accepted.lemma_map_contains(key, value);
        vstd::set_lib::range_set_properties(0int, end);
        if indexed_keys(end, selected, key).contains(value) {
            let i = choose|i: int| accepted.contains(i) && value == key(i);
            assert(0 <= i < end && selected(i) && key(i) == value);
        } else if exists|i: int| 0 <= i < end && selected(i) && (#[trigger] key(i)) == value {
            let i = choose|i: int| 0 <= i < end && selected(i) && (#[trigger] key(i)) == value;
            assert(accepted.contains(i) && value == key(i));
        }
    }

    pub open spec fn indexed_union<K>(end: int, members: spec_fn(int) -> Set<K>) -> Set<K>
    {
        indexed_keys(end, |_i: int| true, members).flatten()
    }

    pub broadcast proof fn indexed_union_matches<K>(end: int, members: spec_fn(int) -> Set<K>, value: K)
        ensures #[trigger] indexed_union(end, members).contains(value) <==>
            exists|i: int| 0 <= i < end && (#[trigger] members(i)).contains(value),
    {
        let sets = indexed_keys(end, |_i: int| true, members);
        sets.lemma_flatten_contains(value);
        if indexed_union(end, members).contains(value) {
            let part = choose|part: Set<K>| sets.contains(part) && part.contains(value);
            indexed_key_matches(end, |_i: int| true, members, part);
            let i = choose|i: int| 0 <= i < end && (#[trigger] members(i)) == part;
            assert(members(i).contains(value));
        } else if exists|i: int| 0 <= i < end && (#[trigger] members(i)).contains(value) {
            let i = choose|i: int| 0 <= i < end && (#[trigger] members(i)).contains(value);
            indexed_key_matches(end, |_i: int| true, members, members(i));
            assert(sets.contains(members(i)));
        }
    }

        }
}

#[cfg(verus_keep_ghost)]
use self::indexed_sets::{indexed_key_matches, indexed_keys, indexed_union, indexed_union_matches};

verus! {

/// Registration sequences encode command arguments, operation order and scheduling priority.
pub fn ordered_array_field(field: &str) -> (ordered: bool)
    ensures ordered == (field@ == "argv"@ || field@ == "version_argv"@ ||
        field@ == "operations"@ || field@ == "priority"@),
{
    equal_text(field, "argv") || equal_text(field, "version_argv") ||
        equal_text(field, "operations") || equal_text(field, "priority")
}

/// Classifier status codes occupy the first colon-delimited field of the diagnostic.
pub fn classification_code(field: &str) -> (code: &str)
    ensures code@ == if field.spec_bytes().len() >= 2
        && field.spec_bytes()[0] == "E_".spec_bytes()[0]
        && field.spec_bytes()[1] == "E_".spec_bytes()[1] {
        field@
    } else { "E_WORKFLOW_INPUT"@ },
{
    let bytes = field.as_bytes();
    proof { reveal_strlit("E_"); vstd::string::is_ascii_spec_bytes("E_"); }
    let prefix = "E_".as_bytes();
    if bytes.len() >= 2 && bytes[0] == prefix[0] && bytes[1] == prefix[1] { field }
    else { "E_WORKFLOW_INPUT" }
}

/// A shared record changes source only when both backing registry paths exist and differ.
pub fn register_path_change(fields: &mut Vec<String>, base: Option<&str>, candidate: Option<&str>)
    -> (changed: bool)
    ensures
        match (base, candidate) {
            (Some(a), Some(b)) if a@ != b@ =>
                final(fields).len() == old(fields).len() + 1 &&
                final(fields)@.drop_last() == old(fields)@ && final(fields)@.last()@ == "/$registry_path"@,
            _ => final(fields)@ == old(fields)@,
        },
        changed == (final(fields).len() != 0),
{
    if let (Some(a), Some(b)) = (base, candidate) {
        if !equal_text(a, b) {
            fields.push("/$registry_path".to_owned());
        }
    }
    !fields.is_empty()
}

#[derive(Copy)]
pub enum EdgeKind {
    Compile,
    BuildInput,
    RuntimeInput,
    TestExecution,
    JudgeTrigger,
}

impl Clone for EdgeKind {
    fn clone(&self) -> (out: Self)
        ensures out == *self,
    { *self }
}

impl EdgeKind {
    pub open spec fn rank_spec(&self) -> u8 {
        match self {
            Self::Compile => 0,
            Self::BuildInput => 1,
            Self::RuntimeInput => 2,
            Self::TestExecution => 3,
            Self::JudgeTrigger => 4,
        }
    }

    pub fn rank(&self) -> (rank: u8)
        ensures rank == self.rank_spec(),
    {
        match self {
            Self::Compile => 0,
            Self::BuildInput => 1,
            Self::RuntimeInput => 2,
            Self::TestExecution => 3,
            Self::JudgeTrigger => 4,
        }
    }

    pub open spec fn order_spec(&self, other: &Self) -> Ordering {
        if self.rank_spec() < other.rank_spec() { Ordering::Less }
        else if self.rank_spec() > other.rank_spec() { Ordering::Greater }
        else { Ordering::Equal }
    }

    pub fn compare(&self, other: &Self) -> (order: Ordering)
        ensures order == self.order_spec(other),
    {
        let rank = self.rank();
        let other_rank = other.rank();
        if rank < other_rank { Ordering::Less }
        else if rank > other_rank { Ordering::Greater }
        else { Ordering::Equal }
    }

    pub open spec fn wire_spec(&self) -> Seq<u8> {
        match self {
            Self::Compile => "compile".spec_bytes(),
            Self::BuildInput => "build-input".spec_bytes(),
            Self::RuntimeInput => "runtime-input".spec_bytes(),
            Self::TestExecution => "test-execution".spec_bytes(),
            Self::JudgeTrigger => "judge-trigger".spec_bytes(),
        }
    }

    pub fn wire_name(&self) -> (name: &'static str)
        ensures name.spec_bytes() == self.wire_spec(),
    {
        match self {
            Self::Compile => "compile",
            Self::BuildInput => "build-input",
            Self::RuntimeInput => "runtime-input",
            Self::TestExecution => "test-execution",
            Self::JudgeTrigger => "judge-trigger",
        }
    }

    pub fn from_wire(name: &str) -> (kind: Option<Self>)
        ensures
            kind.is_some() <==> exists|k: Self| k.wire_spec() == name.spec_bytes(),
            kind matches Some(k) ==> k.wire_spec() == name.spec_bytes(),
    {
        let kind = if compare_bytes(name.as_bytes(), "compile".as_bytes()) == 0 {
            Some(Self::Compile)
        } else if compare_bytes(name.as_bytes(), "build-input".as_bytes()) == 0 {
            Some(Self::BuildInput)
        } else if compare_bytes(name.as_bytes(), "runtime-input".as_bytes()) == 0 {
            Some(Self::RuntimeInput)
        } else if compare_bytes(name.as_bytes(), "test-execution".as_bytes()) == 0 {
            Some(Self::TestExecution)
        } else if compare_bytes(name.as_bytes(), "judge-trigger".as_bytes()) == 0 {
            Some(Self::JudgeTrigger)
        } else {
            proof {
                assert forall|k: Self| k.wire_spec() != name.spec_bytes() by {
                    match k {
                        Self::Compile => {},
                        Self::BuildInput => {},
                        Self::RuntimeInput => {},
                        Self::TestExecution => {},
                        Self::JudgeTrigger => {},
                    }
                }
            }
            None
        };
        proof {
            if let Some(k) = kind {
                assert(k.wire_spec() == name.spec_bytes());
                assert(exists|accepted: Self| accepted.wire_spec() == name.spec_bytes());
            }
        }
        kind
    }
}

pub proof fn edge_kind_order_laws(a: EdgeKind, b: EdgeKind, c: EdgeKind)
    ensures
        a.rank_spec() <= 4,
        (a.rank_spec() == b.rank_spec()) == (a == b),
        (a.order_spec(&b) == Ordering::Equal) == (a == b),
        (a.order_spec(&b) == Ordering::Less) == (b.order_spec(&a) == Ordering::Greater),
        a.order_spec(&b) == Ordering::Less && b.order_spec(&c) == Ordering::Less
            ==> a.order_spec(&c) == Ordering::Less,
{}

pub proof fn edge_kind_wire_unique(a: EdgeKind, b: EdgeKind)
    ensures (a.wire_spec() == b.wire_spec()) == (a == b),
{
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
    assert("runtime-input".spec_bytes()[0] == 114);
    assert("judge-trigger".spec_bytes()[0] == 106);
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for EdgeKind {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}

impl PartialEq for EdgeKind {
    fn eq(&self, other: &Self) -> (equal: bool)
        ensures equal == (*self == *other),
    {
        self.rank() == other.rank()
    }
}

impl Eq for EdgeKind {}

/// Registered inputs, tools and environment variables share the same edge rules.
#[derive(Copy, Clone)]
pub enum EndpointRole { File, Project, Script, Resource, Test, Judge, Operation }

/// Registration operations normally carry a name. Other JSON values retain their
/// serde_json equality class, including null from a missing action field.
#[derive(Clone, Copy)]
pub enum PlanOperation<'a> { Name(&'a str), Other(usize) }

pub struct PlanAction<'a> {
    pub owner: &'a str,
    pub role: EndpointRole,
    pub operation: PlanOperation<'a>,
}

pub open spec fn same_operation(a: PlanOperation, b: PlanOperation) -> bool {
    match (a, b) {
        (PlanOperation::Name(a), PlanOperation::Name(b)) => a@ == b@,
        (PlanOperation::Other(a), PlanOperation::Other(b)) => a == b,
        _ => false,
    }
}

fn action_in_plan(action: &PlanAction, operations: &[PlanOperation]) -> (found: bool)
    ensures found == ((action.role == EndpointRole::Project || action.role == EndpointRole::Script)
        && exists|j: int| 0 <= j < operations.len() && same_operation(action.operation, operations@[j])),
{
    if !matches!(action.role, EndpointRole::Project | EndpointRole::Script) { return false; }
    for j in 0..operations.len()
        invariant action.role == EndpointRole::Project || action.role == EndpointRole::Script,
            forall|k: int| 0 <= k < j ==> !same_operation(action.operation, operations@[k]),
    {
        let equal = match (action.operation, operations[j]) {
            (PlanOperation::Name(a), PlanOperation::Name(b)) => equal_text(a, b),
            (PlanOperation::Other(a), PlanOperation::Other(b)) => a == b,
            _ => false,
        };
        if equal {
            assert(same_operation(action.operation, operations@[j as int]));
            assert(exists|k: int| 0 <= k < operations.len() && same_operation(action.operation, operations@[k]));
            return true;
        }
    }
    false
}

pub open spec fn action_owners(actions: Seq<PlanAction>, operations: Seq<PlanOperation>, end: int)
    -> Set<Seq<u8>>
{
    indexed_keys(end, |i: int| (actions[i].role == EndpointRole::Project || actions[i].role == EndpointRole::Script)
            && exists|j: int| 0 <= j < operations.len() && same_operation(actions[i].operation, operations[j]),
        |i: int| actions[i].owner.spec_bytes())
}

pub broadcast proof fn action_owners_membership(actions: Seq<PlanAction>, operations: Seq<PlanOperation>, end: int, key: Seq<u8>)
    ensures (#[trigger] action_owners(actions, operations, end).contains(key)) <==>
        exists|i: int| 0 <= i < end && actions[i].owner.spec_bytes() == key
        && (actions[i].role == EndpointRole::Project || actions[i].role == EndpointRole::Script)
        && exists|j: int| 0 <= j < operations.len() && same_operation(actions[i].operation, operations[j]),
{
    let selected = |i: int| (actions[i].role == EndpointRole::Project || actions[i].role == EndpointRole::Script)
            && exists|j: int| 0 <= j < operations.len() && same_operation(actions[i].operation, operations[j]);
    let project = |i: int| actions[i].owner.spec_bytes();
    indexed_key_matches(end, selected, project, key);
    assert(action_owners(actions, operations, end) == indexed_keys(end, selected, project));
    if indexed_keys(end, selected, project).contains(key) {
        let i = choose|i: int| 0 <= i < end && selected(i) && (#[trigger] project(i)) == key;
        assert(0 <= i < end && actions[i].owner.spec_bytes() == key
        && (actions[i].role == EndpointRole::Project || actions[i].role == EndpointRole::Script)
        && exists|j: int| 0 <= j < operations.len() && same_operation(actions[i].operation, operations[j]));
    } else if exists|i: int| 0 <= i < end && actions[i].owner.spec_bytes() == key
        && (actions[i].role == EndpointRole::Project || actions[i].role == EndpointRole::Script)
        && exists|j: int| 0 <= j < operations.len() && same_operation(actions[i].operation, operations[j]) {
        let i = choose|i: int| 0 <= i < end && actions[i].owner.spec_bytes() == key
        && (actions[i].role == EndpointRole::Project || actions[i].role == EndpointRole::Script)
        && exists|j: int| 0 <= j < operations.len() && same_operation(actions[i].operation, operations[j]);
        assert(0 <= i < end && selected(i) && (project(i)) == key);
    }
}

/// Direct test definitions and every registered project/script whose action occurs in the plan.
pub fn plan_owner_names<'a>(mut definitions: Vec<&'a str>, actions: &[PlanAction<'a>],
    operations: &[PlanOperation]) -> (out: Vec<&'a str>)
    ensures ordered_names(out@), name_members(out@) == name_members(definitions@)
        + action_owners(actions@, operations@, actions.len() as int),
{
    broadcast use {action_owners_membership, name_members_membership};
    let ghost direct = name_members(definitions@);
    assert(action_owners(actions@, operations@, 0) =~= Set::<Seq<u8>>::empty());
    for i in 0..actions.len()
        invariant name_members(definitions@) == direct + action_owners(actions@, operations@, i as int),
    {
        let action = &actions[i];
        let matched = action_in_plan(action, operations);
        proof {
            let prior = action_owners(actions@, operations@, i as int);
            let more = action_owners(actions@, operations@, i as int + 1);
            assert forall|key: Seq<u8>| more.contains(key) == (prior.contains(key)
                || matched && key == action.owner.spec_bytes()) by {
                action_owners_membership(actions@, operations@, i as int, key);
                action_owners_membership(actions@, operations@, i as int + 1, key);
                if more.contains(key) && !prior.contains(key) {
                    let k = choose|k: int| 0 <= k < i as int + 1 && actions@[k].owner.spec_bytes() == key
                        && (actions@[k].role == EndpointRole::Project || actions@[k].role == EndpointRole::Script)
                        && exists|j: int| 0 <= j < operations.len() && same_operation(actions@[k].operation, operations@[j]);
                    if k < i { assert(prior.contains(key)); }
                    assert(k == i);
                }
            }
        }
        if matched {
            proof { name_members_push(definitions@, action.owner); }
            definitions.push(action.owner);
        }
        assert(name_members(definitions@) =~= direct + action_owners(actions@, operations@, i as int + 1));
    }
    name_inventory(&definitions)
}

/// Complete allowed relation, stated by destination rather than dispatch order.
pub open spec fn permitted_types(kind: EdgeKind, from: EndpointRole, to: EndpointRole) -> bool {
    use EndpointRole::*;
    let source = from == File || from == Project || from == Script || from == Resource;
    match to {
        File => kind == EdgeKind::RuntimeInput && from == File,
        Project => (kind == EdgeKind::Compile && (from == File || from == Project))
            || ((kind == EdgeKind::BuildInput || kind == EdgeKind::RuntimeInput) && source),
        Operation => kind == EdgeKind::RuntimeInput && from == Resource,
        Script => (kind == EdgeKind::BuildInput || kind == EdgeKind::RuntimeInput) && source,
        Test => kind == EdgeKind::TestExecution && source,
        Judge => (kind == EdgeKind::RuntimeInput && source)
            || (kind == EdgeKind::JudgeTrigger && source && from != Script),
        _ => false,
    }
}

pub fn valid_node_roles(kind: EdgeKind, from: EndpointRole, to: EndpointRole) -> (valid: bool)
    ensures valid == permitted_types(kind, from, to),
{
    use EndpointRole::*;
    let source = matches!(from, File | Project | Script | Resource);
    match kind {
        EdgeKind::Compile => matches!(from, File | Project) && matches!(to, Project),
        EdgeKind::BuildInput => source && matches!(to, Project | Script),
        EdgeKind::RuntimeInput => (source && matches!(to, Project | Script | Judge))
            || (matches!(from, File) && matches!(to, File))
            || (matches!(from, Resource) && matches!(to, Operation)),
        EdgeKind::TestExecution => source && matches!(to, Test),
        EdgeKind::JudgeTrigger => source && !matches!(from, Script) && matches!(to, Judge),
    }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::OrdSpecImpl for EdgeKind {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering {
        self.order_spec(other)
    }
}

impl Ord for EdgeKind {
    fn cmp(&self, other: &Self) -> (order: Ordering)
        ensures order == self.order_spec(other),
    {
        self.compare(other)
    }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for EdgeKind {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(self.order_spec(other))
    }
}

impl PartialOrd for EdgeKind {
    fn partial_cmp(&self, other: &Self) -> (order: Option<Ordering>)
        ensures order == Some(self.order_spec(other)),
    {
        Some(self.compare(other))
    }
}

pub struct Edge {
    pub from: String,
    pub kind: EdgeKind,
    pub to: String,
}

#[derive(Copy)]
pub enum Origin {
    Base,
    Candidate,
    Both,
}

impl Clone for Origin {
    fn clone(&self) -> (out: Self)
        ensures out == *self,
    { *self }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Origin {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}

impl PartialEq for Origin {
    fn eq(&self, other: &Self) -> (equal: bool)
        ensures equal == (*self == *other),
    {
        match (self, other) {
            (Self::Base, Self::Base) | (Self::Candidate, Self::Candidate)
                | (Self::Both, Self::Both) => true,
            _ => false,
        }
    }
}

impl Eq for Origin {}

pub struct UnionEdge {
    pub edge: Edge,
    pub origin: Origin,
}

/// Only edges added or removed between the two endpoints seed a change.
pub fn changed_edge(row: &UnionEdge) -> (edge: Option<&Edge>)
    ensures edge == if row.origin == Origin::Both { None } else { Some(&row.edge) },
{
    match row.origin {
        Origin::Base | Origin::Candidate => Some(&row.edge),
        Origin::Both => None,
    }
}

impl Clone for UnionEdge {
    fn clone(&self) -> (out: Self)
        ensures out == *self,
    { Self { edge: self.edge.clone(), origin: self.origin } }
}

impl Edge {
    pub open spec fn key(&self) -> (Seq<u8>, u8, Seq<u8>) {
        (self.from_bytes(), self.kind.rank_spec(), self.to_bytes())
    }
    pub open spec fn from_bytes(&self) -> Seq<u8> {
        vstd::utf8::encode_utf8(self.from@)
    }

    pub open spec fn to_bytes(&self) -> Seq<u8> {
        vstd::utf8::encode_utf8(self.to@)
    }

    pub open spec fn same(&self, other: &Self) -> bool {
        self.from_bytes() == other.from_bytes() && self.kind == other.kind
            && self.to_bytes() == other.to_bytes()
    }

    pub open spec fn less(&self, other: &Self) -> bool {
        byte_lt(self.from_bytes(), other.from_bytes())
            || self.from_bytes() == other.from_bytes() && (
                self.kind.rank_spec() < other.kind.rank_spec()
                || self.kind == other.kind && byte_lt(self.to_bytes(), other.to_bytes()))
    }

    pub open spec fn order_spec(&self, other: &Self) -> Ordering {
        if self.same(other) { Ordering::Equal }
        else if self.less(other) { Ordering::Less }
        else { Ordering::Greater }
    }

    pub fn compare(&self, other: &Self) -> (order: Ordering)
        ensures order == self.order_spec(other),
    {
        proof { edge_order_laws(self, other, other); }
        let from = compare_bytes(self.from.as_str().as_bytes(), other.from.as_str().as_bytes());
        if from < 0 { return Ordering::Less; }
        if from > 0 { return Ordering::Greater; }
        let kind = self.kind.compare(&other.kind);
        match kind {
            Ordering::Less => { return Ordering::Less; },
            Ordering::Greater => { return Ordering::Greater; },
            Ordering::Equal => {},
        }
        let to = compare_bytes(self.to.as_str().as_bytes(), other.to.as_str().as_bytes());
        if to < 0 { Ordering::Less }
        else if to > 0 { Ordering::Greater }
        else { Ordering::Equal }
    }
}

impl Clone for Edge {
    fn clone(&self) -> (out: Self)
        ensures out == *self,
    {
        Self { from: self.from.clone(), kind: self.kind, to: self.to.clone() }
    }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Edge {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}

impl PartialEq for Edge {
    fn eq(&self, other: &Self) -> (equal: bool)
        ensures equal == self.same(other),
    {
        match self.compare(other) {
            Ordering::Equal => true,
            _ => false,
        }
    }
}

impl Eq for Edge {}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::OrdSpecImpl for Edge {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering { self.order_spec(other) }
}

impl Ord for Edge {
    fn cmp(&self, other: &Self) -> (order: Ordering)
        ensures order == self.order_spec(other),
    {
        self.compare(other)
    }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Edge {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(self.order_spec(other))
    }
}

impl PartialOrd for Edge {
    fn partial_cmp(&self, other: &Self) -> (order: Option<Ordering>)
        ensures order == Some(self.order_spec(other)),
    {
        Some(self.compare(other))
    }
}


pub proof fn edge_order_laws(a: &Edge, b: &Edge, c: &Edge)
    ensures
        (a.order_spec(b) == Ordering::Equal) == a.same(b),
        (a.order_spec(b) == Ordering::Less) == (b.order_spec(a) == Ordering::Greater),
        a.order_spec(b) == Ordering::Less && b.order_spec(c) == Ordering::Less
            ==> a.order_spec(c) == Ordering::Less,
{
    byte_trichotomy(a.from_bytes(), b.from_bytes());
    byte_trichotomy(a.to_bytes(), b.to_bytes());
    byte_lt_asymmetric(a.from_bytes(), b.from_bytes());
    byte_lt_asymmetric(a.to_bytes(), b.to_bytes());
    if byte_lt(a.from_bytes(), b.from_bytes()) { byte_lt_strict(a.from_bytes(), b.from_bytes()); }
    if byte_lt(b.from_bytes(), a.from_bytes()) { byte_lt_strict(b.from_bytes(), a.from_bytes()); }
    if byte_lt(a.to_bytes(), b.to_bytes()) { byte_lt_strict(a.to_bytes(), b.to_bytes()); }
    if byte_lt(b.to_bytes(), a.to_bytes()) { byte_lt_strict(b.to_bytes(), a.to_bytes()); }
    edge_kind_order_laws(a.kind, b.kind, c.kind);
    if a.less(b) && b.less(c) {
        if byte_lt(a.from_bytes(), b.from_bytes()) && byte_lt(b.from_bytes(), c.from_bytes()) {
            byte_lt_transitive(a.from_bytes(), b.from_bytes(), c.from_bytes());
        }
        if a.from_bytes() == b.from_bytes() && b.from_bytes() == c.from_bytes()
            && a.kind == b.kind && b.kind == c.kind
            && byte_lt(a.to_bytes(), b.to_bytes()) && byte_lt(b.to_bytes(), c.to_bytes()) {
            byte_lt_transitive(a.to_bytes(), b.to_bytes(), c.to_bytes());
        }
        assert(a.less(c));
        if byte_lt(a.from_bytes(), c.from_bytes()) { byte_lt_strict(a.from_bytes(), c.from_bytes()); }
        if byte_lt(a.to_bytes(), c.to_bytes()) { byte_lt_strict(a.to_bytes(), c.to_bytes()); }
    }
}

pub proof fn edge_obeys_cmp()
    ensures vstd::laws_cmp::obeys_cmp::<Edge>(),
{
    use vstd::std_specs::cmp::{PartialEqSpec, PartialOrdSpec, OrdSpec};
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    assert forall|a: Edge, b: Edge|
        a.partial_cmp_spec(&b) == Some(Ordering::Less)
            <==> b.partial_cmp_spec(&a) == Some(Ordering::Greater) by {
        edge_order_laws(&a, &b, &b);
    }
    assert forall|a: Edge, b: Edge, c: Edge|
        a.partial_cmp_spec(&b) == Some(Ordering::Less)
            && b.partial_cmp_spec(&c) == Some(Ordering::Less)
            implies a.partial_cmp_spec(&c) == Some(Ordering::Less) by {
        edge_order_laws(&a, &b, &c);
    }
    assert forall|a: Edge, b: Edge, c: Edge|
        a.partial_cmp_spec(&b) == Some(Ordering::Greater)
            && b.partial_cmp_spec(&c) == Some(Ordering::Greater)
            implies a.partial_cmp_spec(&c) == Some(Ordering::Greater) by {
        edge_order_laws(&a, &b, &c);
        edge_order_laws(&b, &c, &a);
        edge_order_laws(&c, &b, &a);
    }
}

/// Preserve the exact BTreeSet row while exposing its proved full edge order.
pub fn edge_inventory<'a>(edges: &BTreeSet<&'a Edge>) -> (out: Vec<&'a Edge>)
    requires vstd::std_specs::btree::btree_set_wf(edges),
    ensures
        out@.to_set() == edges@,
        out@.no_duplicates(),
        out.len() == edges@.len(),
        forall|i: int, j: int| 0 <= i < j < out.len()
            ==> (#[trigger] out@[i]).order_spec(#[trigger] out@[j]) == Ordering::Less,
{
    proof {
        edge_obeys_cmp();
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        assert(vstd::laws_cmp::obeys_cmp::<&Edge>());
    }
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut iter = edges.iter();
    let ghost original = vstd::std_specs::iter::IteratorSpec::remaining(&iter);
    let ghost contents = original.unref();
    proof {
        use vstd::std_specs::cmp::OrdSpec;
        broadcast use vstd::std_specs::btree::axiom_increasing_seq_meaning;
        assert(vstd::std_specs::btree::increasing_seq(original));
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        vstd::std_specs::btree::axiom_increasing_seq_meaning(original);
        assert forall|i: int, j: int| 0 <= i < j < contents.len()
            implies (#[trigger] contents[i]).order_spec(#[trigger] contents[j]) == Ordering::Less by {
            assert(0 <= i < j < original.len());
            assert(<&&Edge as OrdSpec>::cmp_spec(&original[i], &original[j]) is Less);
        }
        contents.unique_seq_to_set();
    }
    let mut out = Vec::with_capacity(edges.len());
    loop
        invariant
            vstd::std_specs::iter::IteratorSpec::remaining(&iter) == original.skip(out.len() as int),
            original.unref() == contents, original.len() == contents.len(),
            0 <= out.len() as int <= contents.len(),
            out@ == contents.take(out.len() as int),
            contents.to_set() == edges@,
            contents.no_duplicates(),
            contents.len() == edges@.len(),
            forall|i: int, j: int| 0 <= i < j < contents.len()
                ==> (#[trigger] contents[i]).order_spec(#[trigger] contents[j]) == Ordering::Less,
        decreases contents.len() - out.len() as int,
    {
        let ghost pos = out.len() as int;
        match iter.next() {
            None => {
                assert(out@ == contents);
                return out;
            },
            Some(edge) => {
                proof {
                    assert(*edge == contents[pos]);
                    assert(contents.take(pos+1) =~= contents.take(pos).push(*edge));
                }
                out.push(*edge);
            },
        }
    }
}

#[cfg(verus_keep_ghost)]
pub type EdgeKey = (Seq<u8>, u8, Seq<u8>);

pub open spec fn reference_edge_keys(edges: Seq<&Edge>) -> Seq<EdgeKey> {
    edges.map_values(|edge: &Edge| edge.key())
}

pub open spec fn union_edge_keys(edges: Seq<UnionEdge>) -> Seq<EdgeKey> {
    edges.map_values(|edge: UnionEdge| edge.edge.key())
}

#[verifier::opaque]
pub open spec fn ordered_edges(edges: Seq<&Edge>) -> bool {
    forall|i: int, j: int| 0 <= i < j < edges.len()
        ==> (#[trigger] edges[i]).order_spec(#[trigger] edges[j]) == Ordering::Less
}

#[verifier::opaque]
pub open spec fn ordered_union(edges: Seq<UnionEdge>) -> bool {
    forall|i: int, j: int| 0 <= i < j < edges.len()
        ==> (#[trigger] edges[i]).edge.order_spec(&(#[trigger] edges[j]).edge) == Ordering::Less
}

pub open spec fn exact_origin(origin: Origin, in_base: bool, in_candidate: bool) -> bool {
    match origin {
        Origin::Base => in_base && !in_candidate,
        Origin::Candidate => !in_base && in_candidate,
        Origin::Both => in_base && in_candidate,
    }
}

fn owned_edge_inventory<'a>(edges: &'a BTreeSet<Edge>) -> (out: Vec<&'a Edge>)
    requires vstd::std_specs::btree::btree_set_wf(edges),
    ensures out.len() == edges@.len(), ordered_edges(out@),
        reference_edge_keys(out@).to_set() == edges@.map(|edge: Edge| edge.key()),
{
    proof { edge_obeys_cmp(); reveal(ordered_edges); }
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut iter = edges.iter();
    let ghost original = vstd::std_specs::iter::IteratorSpec::remaining(&iter);
    let ghost contents = original.unref();
    proof {
        use vstd::std_specs::cmp::OrdSpec;
        broadcast use vstd::std_specs::btree::axiom_increasing_seq_meaning;
        assert(vstd::std_specs::btree::increasing_seq(original));
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        vstd::std_specs::btree::axiom_increasing_seq_meaning(original);
        assert forall|i: int, j: int| 0 <= i < j < contents.len()
            implies #[trigger] contents[i].order_spec(&contents[j]) == Ordering::Less by {
            assert(0 <= i < j < original.len());
            assert(<&Edge as OrdSpec>::cmp_spec(&original[i], &original[j]) is Less);
        }
        contents.unique_seq_to_set();
    }
    let mut out: Vec<&Edge> = Vec::with_capacity(edges.len());
    loop
        invariant vstd::std_specs::iter::IteratorSpec::remaining(&iter) == original.skip(out.len() as int), 0 <= out.len() as int <= contents.len(),
            original.unref() == contents, original.len() == contents.len(),
            forall|i: int| 0 <= i < out.len() ==> *(#[trigger] out@[i]) == contents[i],
            contents.to_set() == edges@, contents.len() == edges@.len(),
            forall|i: int, j: int| 0 <= i < j < contents.len()
                ==> #[trigger] contents[i].order_spec(&contents[j]) == Ordering::Less,
        decreases contents.len() - out.len() as int,
    {
        let ghost pos = out.len() as int;
        match iter.next() {
            None => {
                proof {
                    reveal(ordered_edges);
                    contents.lemma_to_set_map_commutes(|edge: Edge| edge.key());
                    assert(reference_edge_keys(out@) =~= contents.map_values(|edge: Edge| edge.key()));
                    assert forall|i: int, j: int| 0 <= i < j < out.len()
                        implies (#[trigger] out@[i]).order_spec(#[trigger] out@[j]) == Ordering::Less by {
                        assert(*out@[i] == contents[i]);
                        assert(*out@[j] == contents[j]);
                        assert(contents[i].order_spec(&contents[j]) == Ordering::Less);
                    }
                }
                return out;
            },
            Some(edge) => { out.push(edge); },
        }
    }
}

proof fn less_keys_differ(a: &Edge, b: &Edge)
    requires a.order_spec(b) == Ordering::Less,
    ensures a.key() != b.key(),
{
    edge_kind_order_laws(a.kind, b.kind, b.kind);
    if a.key() == b.key() {
        if byte_lt(a.from_bytes(), b.from_bytes()) {
            byte_lt_strict(a.from_bytes(), b.from_bytes());
        }
        if byte_lt(a.to_bytes(), b.to_bytes()) {
            byte_lt_strict(a.to_bytes(), b.to_bytes());
        }
    }
}

proof fn selected_before_tail(edges: Seq<&Edge>, at: int, edge: &Edge, take: bool)
    requires ordered_edges(edges), 0 <= at <= edges.len(),
        take ==> at < edges.len() && edge.same(edges[at]),
        !take && at < edges.len() ==> edge.order_spec(edges[at]) == Ordering::Less,
    ensures forall|j: int| at + (if take { 1int } else { 0int }) <= j < edges.len()
        ==> edge.order_spec(#[trigger] edges[j]) == Ordering::Less,
{
    reveal(ordered_edges);
    assert forall|j: int| at + (if take { 1int } else { 0int }) <= j < edges.len()
        implies edge.order_spec(#[trigger] edges[j]) == Ordering::Less by {
        if j > at {
            assert(edges[at].order_spec(edges[j]) == Ordering::Less);
            if !take { edge_order_laws(edge, edges[at], edges[j]); }
        }
    }
}

proof fn excluded_key(edges: Seq<&Edge>, at: int, out: Seq<UnionEdge>, edge: &Edge)
    requires 0 <= at <= edges.len(),
        reference_edge_keys(edges.take(at)).to_set().subset_of(union_edge_keys(out).to_set()),
        forall|i: int| 0 <= i < out.len()
            ==> (#[trigger] out[i]).edge.order_spec(edge) == Ordering::Less,
        forall|j: int| at <= j < edges.len()
            ==> edge.order_spec(#[trigger] edges[j]) == Ordering::Less,
    ensures !reference_edge_keys(edges).to_set().contains(edge.key()),
{
    assert forall|j: int| 0 <= j < edges.len()
        implies (#[trigger] edges[j]).key() != edge.key() by {
        if j >= at { less_keys_differ(edge, edges[j]); }
        else {
            assert(reference_edge_keys(edges.take(at))[j] == edges[j].key());
            assert(reference_edge_keys(edges.take(at)).to_set().contains(edges[j].key()));
            assert(union_edge_keys(out).to_set().contains(edges[j].key()));
            let i = choose|i: int| 0 <= i < out.len() && out[i].edge.key() == edges[j].key();
            less_keys_differ(&out[i].edge, edge);
        }
    }
    if reference_edge_keys(edges).to_set().contains(edge.key()) {
        let j = choose|j: int| 0 <= j < edges.len() && reference_edge_keys(edges)[j] == edge.key();
        assert(edges[j].key() == edge.key());
    }
}

proof fn ordered_union_push(out: Seq<UnionEdge>, next: UnionEdge)
    requires ordered_union(out),
        forall|i: int| 0 <= i < out.len()
            ==> (#[trigger] out[i]).edge.order_spec(&next.edge) == Ordering::Less,
    ensures ordered_union(out.push(next)),
{
    reveal(ordered_union);
}

#[verifier::opaque]
pub closed spec fn union_origins(out: Seq<UnionEdge>, base: Seq<&Edge>, candidate: Seq<&Edge>) -> bool {
    forall|i: int| 0 <= i < out.len() ==> exact_origin((#[trigger] out[i]).origin,
        reference_edge_keys(base).to_set().contains(out[i].edge.key()),
        reference_edge_keys(candidate).to_set().contains(out[i].edge.key()))
}

#[verifier::opaque]
closed spec fn union_prefix(out: Seq<UnionEdge>, base: Seq<&Edge>, candidate: Seq<&Edge>, bi: int, ci: int) -> bool {
    union_edge_keys(out).to_set() == reference_edge_keys(base.take(bi)).to_set()
        + reference_edge_keys(candidate.take(ci)).to_set()
}

#[verifier::opaque]
closed spec fn before_rest(out: Seq<UnionEdge>, edges: Seq<&Edge>, at: int) -> bool {
    forall|i: int, j: int| 0 <= i < out.len() && at <= j < edges.len()
        ==> (#[trigger] out[i]).edge.order_spec(#[trigger] edges[j]) == Ordering::Less
}

#[verifier::opaque]
closed spec fn merge_state(out: Seq<UnionEdge>, base: Seq<&Edge>, candidate: Seq<&Edge>, bi: int, ci: int) -> bool {
    ordered_union(out) && union_origins(out, base, candidate)
        && union_prefix(out, base, candidate, bi, ci)
        && before_rest(out, base, bi) && before_rest(out, candidate, ci)
}

spec fn head_choice(base: Seq<&Edge>, candidate: Seq<&Edge>, bi: int, ci: int,
    edge: &Edge, origin: Origin, tb: bool, tc: bool) -> bool {
    (tb || tc) && exact_origin(origin, tb, tc)
        && (tb ==> bi < base.len() && edge.same(base[bi]))
        && (tc ==> ci < candidate.len() && edge.same(candidate[ci]))
        && (!tb && bi < base.len() ==> edge.order_spec(base[bi]) == Ordering::Less)
        && (!tc && ci < candidate.len() ==> edge.order_spec(candidate[ci]) == Ordering::Less)
}

fn union_head<'a>(base: &[&'a Edge], candidate: &[&'a Edge], bi: usize, ci: usize)
    -> (choice: (&'a Edge, Origin, bool, bool))
    requires bi <= base.len(), ci <= candidate.len(), bi < base.len() || ci < candidate.len(),
    ensures head_choice(base@, candidate@, bi as int, ci as int, choice.0, choice.1, choice.2, choice.3),
{
    if bi == base.len() { (candidate[ci], Origin::Candidate, false, true) }
    else if ci == candidate.len() { (base[bi], Origin::Base, true, false) }
    else {
        match base[bi].compare(candidate[ci]) {
            Ordering::Less => (base[bi], Origin::Base, true, false),
            Ordering::Greater => {
                proof { edge_order_laws(base@[bi as int], candidate@[ci as int], candidate@[ci as int]); }
                (candidate[ci], Origin::Candidate, false, true)
            },
            Ordering::Equal => (base[bi], Origin::Both, true, true),
        }
    }
}

proof fn merge_order_step(out: Seq<UnionEdge>, base: Seq<&Edge>, candidate: Seq<&Edge>,
    bi: int, ci: int, next: UnionEdge, tb: bool, tc: bool)
    requires 0 <= bi <= base.len(), 0 <= ci <= candidate.len(),
        ordered_edges(base), ordered_edges(candidate), ordered_union(out),
        before_rest(out, base, bi), before_rest(out, candidate, ci),
        head_choice(base, candidate, bi, ci, &next.edge, next.origin, tb, tc),
    ensures ordered_union(out.push(next)),
        before_rest(out.push(next), base, bi + (if tb { 1int } else { 0int })),
        before_rest(out.push(next), candidate, ci + (if tc { 1int } else { 0int })),
{
    reveal(before_rest);
    selected_before_tail(base, bi, &next.edge, tb);
    selected_before_tail(candidate, ci, &next.edge, tc);
    assert forall|i: int| 0 <= i < out.len()
        implies (#[trigger] out[i]).edge.order_spec(&next.edge) == Ordering::Less by {
        if tb { assert(out[i].edge.order_spec(base[bi]) == Ordering::Less); }
        else { assert(out[i].edge.order_spec(candidate[ci]) == Ordering::Less); }
    }
    ordered_union_push(out, next);
}

proof fn merge_members_step(out: Seq<UnionEdge>, base: Seq<&Edge>, candidate: Seq<&Edge>,
    bi: int, ci: int, next: UnionEdge, tb: bool, tc: bool)
    requires 0 <= bi <= base.len(), 0 <= ci <= candidate.len(),
        union_prefix(out, base, candidate, bi, ci),
        head_choice(base, candidate, bi, ci, &next.edge, next.origin, tb, tc),
    ensures union_prefix(out.push(next), base, candidate,
        bi + (if tb { 1int } else { 0int }), ci + (if tc { 1int } else { 0int })),
{
    reveal(union_prefix);
    if tb {
        assert(reference_edge_keys(base.take(bi + 1)) =~= reference_edge_keys(base.take(bi)).push(next.edge.key()));
        reference_edge_keys(base.take(bi)).lemma_push_to_set_commute(next.edge.key());
    }
    if tc {
        assert(reference_edge_keys(candidate.take(ci + 1)) =~= reference_edge_keys(candidate.take(ci)).push(next.edge.key()));
        reference_edge_keys(candidate.take(ci)).lemma_push_to_set_commute(next.edge.key());
    }
    out.lemma_push_map_commute(|edge: UnionEdge| edge.edge.key(), next);
    assert(union_edge_keys(out.push(next)) =~= union_edge_keys(out).push(next.edge.key()));
    union_edge_keys(out).lemma_push_to_set_commute(next.edge.key());
    assert(union_edge_keys(out.push(next)).to_set()
        =~= union_edge_keys(out).to_set().insert(next.edge.key()));
    assert((reference_edge_keys(base.take(bi + (if tb { 1int } else { 0int }))).to_set()
        + reference_edge_keys(candidate.take(ci + (if tc { 1int } else { 0int }))).to_set())
        =~= union_edge_keys(out).to_set().insert(next.edge.key()));
}

proof fn merge_origins_step(out: Seq<UnionEdge>, base: Seq<&Edge>, candidate: Seq<&Edge>,
    bi: int, ci: int, next: UnionEdge, tb: bool, tc: bool)
    requires 0 <= bi <= base.len(), 0 <= ci <= candidate.len(),
        ordered_edges(base), ordered_edges(candidate),
        union_origins(out, base, candidate), union_prefix(out, base, candidate, bi, ci),
        before_rest(out, base, bi), before_rest(out, candidate, ci),
        head_choice(base, candidate, bi, ci, &next.edge, next.origin, tb, tc),
    ensures union_origins(out.push(next), base, candidate),
{
    reveal(union_origins); reveal(union_prefix); reveal(before_rest);
    assert forall|i: int| 0 <= i < out.len()
        implies (#[trigger] out[i]).edge.order_spec(&next.edge) == Ordering::Less by {
        if tb { assert(out[i].edge.order_spec(base[bi]) == Ordering::Less); }
        else { assert(out[i].edge.order_spec(candidate[ci]) == Ordering::Less); }
    }
    if !tb {
        selected_before_tail(base, bi, &next.edge, false);
        excluded_key(base, bi, out, &next.edge);
    } else {
        assert(reference_edge_keys(base)[bi] == next.edge.key());
        assert(reference_edge_keys(base).to_set().contains(next.edge.key()));
    }
    if !tc {
        selected_before_tail(candidate, ci, &next.edge, false);
        excluded_key(candidate, ci, out, &next.edge);
    } else {
        assert(reference_edge_keys(candidate)[ci] == next.edge.key());
        assert(reference_edge_keys(candidate).to_set().contains(next.edge.key()));
    }
}

proof fn merge_step(out: Seq<UnionEdge>, base: Seq<&Edge>, candidate: Seq<&Edge>,
    bi: int, ci: int, next: UnionEdge, tb: bool, tc: bool)
    requires 0 <= bi <= base.len(), 0 <= ci <= candidate.len(),
        ordered_edges(base), ordered_edges(candidate), merge_state(out, base, candidate, bi, ci),
        head_choice(base, candidate, bi, ci, &next.edge, next.origin, tb, tc),
    ensures merge_state(out.push(next), base, candidate,
        bi + (if tb { 1int } else { 0int }), ci + (if tc { 1int } else { 0int })),
{
    reveal(merge_state);
    merge_order_step(out, base, candidate, bi, ci, next, tb, tc);
    merge_members_step(out, base, candidate, bi, ci, next, tb, tc);
    merge_origins_step(out, base, candidate, bi, ci, next, tb, tc);
}

/// Merge existing ordered inventories and retain exact endpoint provenance.
fn merge_union(base: &[&Edge], candidate: &[&Edge]) -> (out: Vec<UnionEdge>)
    requires ordered_edges(base@), ordered_edges(candidate@),
    ensures ordered_union(out@), union_origins(out@, base@, candidate@),
        union_edge_keys(out@).to_set()
            == reference_edge_keys(base@).to_set() + reference_edge_keys(candidate@).to_set(),
{
    let mut out: Vec<UnionEdge> = Vec::new();
    assert(merge_state(out@, base@, candidate@, 0, 0)) by {
        reveal(merge_state); reveal(ordered_union); reveal(union_origins);
        reveal(union_prefix); reveal(before_rest);
        assert(union_edge_keys(out@) =~= Seq::<EdgeKey>::empty());
        assert(reference_edge_keys(base@.take(0)) =~= Seq::<EdgeKey>::empty());
        assert(reference_edge_keys(candidate@.take(0)) =~= Seq::<EdgeKey>::empty());
        assert(Seq::<EdgeKey>::empty().to_set() =~= Set::<EdgeKey>::empty());
        assert((Set::<EdgeKey>::empty() + Set::<EdgeKey>::empty()) =~= Set::<EdgeKey>::empty());
    }
    let mut bi: usize = 0;
    let mut ci: usize = 0;
    while bi < base.len() || ci < candidate.len()
        invariant bi <= base.len(), ci <= candidate.len(),
            ordered_edges(base@), ordered_edges(candidate@),
            merge_state(out@, base@, candidate@, bi as int, ci as int),
        decreases (base.len() - bi) + (candidate.len() - ci),
    {
        let (edge, origin, tb, tc) = union_head(base, candidate, bi, ci);
        let next = UnionEdge { edge: edge.clone(), origin };
        proof { merge_step(out@, base@, candidate@, bi as int, ci as int, next, tb, tc); }
        if tb { bi += 1; }
        if tc { ci += 1; }
        out.push(next);
    }
    proof {
        reveal(merge_state); reveal(union_prefix);
        assert(base@.take(bi as int) =~= base@);
        assert(candidate@.take(ci as int) =~= candidate@);
    }
    out
}

proof fn ordered_union_count(out: Seq<UnionEdge>)
    requires ordered_union(out),
    ensures union_edge_keys(out).no_duplicates(),
        out.len() == union_edge_keys(out).to_set().len(),
{
    reveal(ordered_union);
    let keys = union_edge_keys(out);
    assert forall|i: int, j: int| 0 <= i < keys.len() && 0 <= j < keys.len() && i != j
        implies (#[trigger] keys[i]) != (#[trigger] keys[j]) by {
        if i < j { less_keys_differ(&out[i].edge, &out[j].edge); }
        else { less_keys_differ(&out[j].edge, &out[i].edge); }
    }
    keys.unique_seq_to_set();
}

/// Exact typed union: one strictly ordered edge per full key, with both endpoint origins.
pub fn union(base: &BTreeSet<Edge>, candidate: &BTreeSet<Edge>) -> (out: Vec<UnionEdge>)
    requires vstd::std_specs::btree::btree_set_wf(base), vstd::std_specs::btree::btree_set_wf(candidate),
    ensures ordered_union(out@),
        union_edge_keys(out@).no_duplicates(),
        out.len() == (base@.map(|edge: Edge| edge.key()) + candidate@.map(|edge: Edge| edge.key())).len(),
        union_edge_keys(out@).to_set() == base@.map(|edge: Edge| edge.key())
            + candidate@.map(|edge: Edge| edge.key()),
        forall|i: int| 0 <= i < out.len() ==> exact_origin((#[trigger] out@[i]).origin,
            base@.map(|edge: Edge| edge.key()).contains(out@[i].edge.key()),
            candidate@.map(|edge: Edge| edge.key()).contains(out@[i].edge.key())),
{
    let before = owned_edge_inventory(base);
    let after = owned_edge_inventory(candidate);
    let out = merge_union(&before, &after);
    proof { reveal(union_origins); ordered_union_count(out@); }
    out
}


pub open spec fn ordered_names(names: Seq<&str>) -> bool {
    forall|i: int, j: int| 0 <= i < j < names.len()
        ==> byte_lt(#[trigger] names[i].spec_bytes(), #[trigger] names[j].spec_bytes())
}

/// Identity is the complete byte value, independently of string references.
pub open spec fn name_members(names: Seq<&str>) -> Set<Seq<u8>> {
    indexed_keys(names.len() as int, |_i: int| true, |i: int| names[i].spec_bytes())
}

pub broadcast proof fn name_members_membership(names: Seq<&str>, key: Seq<u8>)
    ensures (#[trigger] name_members(names).contains(key)) <==>
        exists|i: int| 0 <= i < names.len()
        && (#[trigger] names[i].spec_bytes()) == key,
{
    let selected = |_i: int| true;
    let project = |i: int| names[i].spec_bytes();
    let end = names.len() as int;
    indexed_key_matches(end, selected, project, key);
    assert(name_members(names) == indexed_keys(end, selected, project));
    if name_members(names).contains(key) {
        let i = choose|i: int| 0 <= i < end && selected(i) && (#[trigger] project(i)) == key;
        assert(names[i].spec_bytes() == key);
    } else if exists|i: int| 0 <= i < names.len() && (#[trigger] names[i].spec_bytes()) == key {
        let i = choose|i: int| 0 <= i < names.len() && (#[trigger] names[i].spec_bytes()) == key;
        assert(selected(i) && project(i) == key);
    }
}

proof fn name_members_push(names: Seq<&str>, next: &str)
    ensures name_members(names.push(next)) == name_members(names).insert(next.spec_bytes()),
{
    broadcast use {name_members_membership};
    assert forall|key: Seq<u8>| name_members(names.push(next)).contains(key)
        == name_members(names).insert(next.spec_bytes()).contains(key) by {
        if name_members(names.push(next)).contains(key) {
            let i = choose|i: int| 0 <= i < names.push(next).len()
                && names.push(next)[i].spec_bytes() == key;
            if i < names.len() { assert(name_members(names).contains(key)); }
        }
        if name_members(names).contains(key) {
            let i = choose|i: int| 0 <= i < names.len() && names[i].spec_bytes() == key;
            assert(names.push(next)[i].spec_bytes() == key);
        }
        if key == next.spec_bytes() {
            assert(names.push(next)[names.len() as int].spec_bytes() == key);
        }
    }
}

proof fn name_members_concat(left: Seq<&str>, right: Seq<&str>)
    ensures name_members(left + right) == name_members(left) + name_members(right),
{
    broadcast use {name_members_membership};
    assert forall|key: Seq<u8>| name_members(left + right).contains(key)
        == (name_members(left) + name_members(right)).contains(key) by {
        if name_members(left + right).contains(key) {
            let i = choose|i: int| 0 <= i < (left + right).len()
                && (left + right)[i].spec_bytes() == key;
            if i < left.len() { assert(name_members(left).contains(key)); }
            else {
                assert(right[i - left.len()].spec_bytes() == key);
                assert(name_members(right).contains(key));
            }
        }
        if name_members(left).contains(key) {
            let i = choose|i: int| 0 <= i < left.len() && left[i].spec_bytes() == key;
            assert((left + right)[i].spec_bytes() == key);
        }
        if name_members(right).contains(key) {
            let i = choose|i: int| 0 <= i < right.len() && right[i].spec_bytes() == key;
            assert((left + right)[left.len() + i].spec_bytes() == key);
        }
    }
}

proof fn name_members_step(names: Seq<&str>, end: int)
    requires 0 <= end < names.len(),
    ensures name_members(names.take(end + 1))
        == name_members(names.take(end)).insert(names[end].spec_bytes()),
{
    broadcast use {name_members_membership};
    assert(names.take(end + 1) =~= names.take(end).push(names[end]));
    name_members_push(names.take(end), names[end]);
}

proof fn ordered_name_count(names: Seq<&str>)
    requires ordered_names(names),
    ensures name_members(names).len() == names.len(),
    decreases names.len(),
{
    broadcast use {name_members_membership};
    if names.len() == 0 {
        assert(name_members(names) =~= Set::<Seq<u8>>::empty());
    } else {
        let prefix = names.drop_last();
        let last = names.last();
        assert(ordered_names(prefix));
        ordered_name_count(prefix);
        assert(!name_members(prefix).contains(last.spec_bytes())) by {
            if name_members(prefix).contains(last.spec_bytes()) {
                let i = choose|i: int| 0 <= i < prefix.len()
                    && prefix[i].spec_bytes() == last.spec_bytes();
                byte_lt_strict(names[i].spec_bytes(), names[names.len() - 1].spec_bytes());
            }
        }
        name_members_push(prefix, last);
        assert(names =~= prefix.push(last));
    }
}

/// Merge two exact inventories, retaining one representative of equal byte values.
fn merge_names<'a>(left: &[&'a str], right: &[&'a str]) -> (out: Vec<&'a str>)
    requires ordered_names(left@), ordered_names(right@),
        left.len() + right.len() <= usize::MAX,
    ensures ordered_names(out@),
        name_members(out@) == name_members(left@) + name_members(right@),
        out.len() <= left.len() + right.len(),
{
    broadcast use {name_members_membership};
    let mut out: Vec<&str> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < left.len() || j < right.len()
        invariant i <= left.len(), j <= right.len(),
            left.len() + right.len() <= usize::MAX,
            ordered_names(left@), ordered_names(right@), ordered_names(out@),
            out.len() <= i + j,
            name_members(out@) == name_members(left@.take(i as int)) + name_members(right@.take(j as int)),
            forall|a: int, b: int| 0 <= a < out.len() && i <= b < left.len()
                ==> byte_lt(#[trigger] out@[a].spec_bytes(), #[trigger] left@[b].spec_bytes()),
            forall|a: int, b: int| 0 <= a < out.len() && j <= b < right.len()
                ==> byte_lt(#[trigger] out@[a].spec_bytes(), #[trigger] right@[b].spec_bytes()),
        decreases (left.len() - i) + (right.len() - j),
    {
        let ghost old_i = i as int;
        let ghost old_j = j as int;
        let ghost old_out = out@;
        let order = if i == left.len() { 1i8 }
            else if j == right.len() { -1i8 }
            else { compare_bytes(left[i].as_bytes(), right[j].as_bytes()) };
        let next: &str;
        if order <= 0 {
            next = left[i];
            i += 1;
            if order == 0 { j += 1; }
            proof {
                assert forall|k: int| j <= k < right.len()
                    implies byte_lt(next.spec_bytes(), #[trigger] right@[k].spec_bytes()) by {
                    if order == 0 {
                        assert(next.spec_bytes() == right@[old_j].spec_bytes());
                    } else if old_j < k {
                        byte_lt_transitive(next.spec_bytes(), right@[old_j].spec_bytes(), right@[k].spec_bytes());
                    }
                }
                name_members_step(left@, old_i);
                if order == 0 { name_members_step(right@, old_j); }
            }
        } else {
            next = right[j];
            j += 1;
            proof {
                assert forall|k: int| i <= k < left.len()
                    implies byte_lt(next.spec_bytes(), #[trigger] left@[k].spec_bytes()) by {
                    if old_i < k {
                        byte_lt_transitive(next.spec_bytes(), left@[old_i].spec_bytes(), left@[k].spec_bytes());
                    }
                }
                name_members_step(right@, old_j);
            }
        }
        proof {
            assert forall|k: int| 0 <= k < old_out.len()
                implies byte_lt(#[trigger] old_out[k].spec_bytes(), next.spec_bytes()) by {}
            assert forall|k: int| i <= k < left.len()
                implies byte_lt(next.spec_bytes(), #[trigger] left@[k].spec_bytes()) by {}
            assert forall|k: int| j <= k < right.len()
                implies byte_lt(next.spec_bytes(), #[trigger] right@[k].spec_bytes()) by {}
            name_members_push(old_out, next);
            assert(name_members(left@.take(i as int)) + name_members(right@.take(j as int))
                =~= name_members(old_out).insert(next.spec_bytes()));
        }
        out.push(next);
    }
    proof {
        assert(left@.take(i as int) =~= left@);
        assert(right@.take(j as int) =~= right@);
    }
    out
}

/// Produce exactly the supplied names using divide-and-conquer merge and deduplication.
pub fn name_inventory<'a>(names: &[&'a str]) -> (out: Vec<&'a str>)
    ensures ordered_names(out@), name_members(out@) == name_members(names@),
        out.len() <= names.len(),
        out.len() == name_members(names@).len(),
    decreases names.len(),
{
    broadcast use {name_members_membership};
    let out = if names.len() <= 1 {
        let mut out = Vec::new();
        if names.len() == 1 { out.push(names[0]); }
        assert(out@ =~= names@);
        out
    } else {
        let mid = names.len() / 2;
        let (a, b) = names.split_at(mid);
        let left = name_inventory(a);
        let right = name_inventory(b);
        let out = merge_names(&left, &right);
        proof {
            assert(names@ =~= a@ + b@);
            name_members_concat(a@, b@);
        }
        out
    };
    proof { ordered_name_count(out@); }
    out
}

/// Check the supplied inventory, including uniqueness, without trusting its producer.
pub fn valid_names(names: &[&str]) -> (valid: bool)
    ensures valid == ordered_names(names@),
{
    let mut end: usize = 1;
    while end < names.len()
        invariant 1 <= end, end <= names.len() || names.len() == 0,
            forall|i: int, j: int| 0 <= i < j < end && j < names.len()
                ==> byte_lt(#[trigger] names@[i].spec_bytes(), #[trigger] names@[j].spec_bytes()),
        decreases names.len() - end,
    {
        let order = compare_bytes(names[end - 1].as_bytes(), names[end].as_bytes());
        if order != -1 {
            proof {
                if order == 0 {
                    if ordered_names(names@) {
                        byte_lt_strict(names@[end as int - 1].spec_bytes(), names@[end as int].spec_bytes());
                    }
                } else {
                    if ordered_names(names@) {
                        byte_lt_transitive(names@[end as int - 1].spec_bytes(), names@[end as int].spec_bytes(),
                            names@[end as int - 1].spec_bytes());
                        byte_lt_strict(names@[end as int - 1].spec_bytes(), names@[end as int - 1].spec_bytes());
                    }
                }
            }
            return false;
        }
        proof {
            assert forall|i: int, j: int| 0 <= i < j < end + 1 && j < names.len()
                implies byte_lt(#[trigger] names@[i].spec_bytes(), #[trigger] names@[j].spec_bytes()) by {
                if j == end && i < end - 1 {
                    byte_lt_transitive(names@[i].spec_bytes(), names@[end as int - 1].spec_bytes(),
                        names@[j].spec_bytes());
                }
            }
        }
        end += 1;
    }
    true
}

/// Exact binary lookup; missing names are never assigned a fallback index.
pub fn name_index(names: &[&str], key: &str) -> (found: Option<usize>)
    requires ordered_names(names@),
    ensures match found {
        Some(i) => i < names.len() && names@[i as int].spec_bytes() == key.spec_bytes(),
        None => forall|i: int| 0 <= i < names.len()
            ==> (#[trigger] names@[i].spec_bytes()) != key.spec_bytes(),
    },
{
    let mut low: usize = 0;
    let mut high = names.len();
    while low < high
        invariant 0 <= low <= high <= names.len(), ordered_names(names@),
            forall|i: int| 0 <= i < low ==> byte_lt(#[trigger] names@[i].spec_bytes(), key.spec_bytes()),
            forall|i: int| high <= i < names.len() ==> byte_lt(key.spec_bytes(), #[trigger] names@[i].spec_bytes()),
        decreases high - low,
    {
        let mid = low + (high - low) / 2;
        let order = compare_bytes(names[mid].as_bytes(), key.as_bytes());
        if order == 0 {
            return Some(mid);
        } else if order == -1 {
            proof {
                assert forall|i: int| 0 <= i < mid + 1
                    implies byte_lt(#[trigger] names@[i].spec_bytes(), key.spec_bytes()) by {
                    if low <= i < mid {
                        byte_lt_transitive(names@[i].spec_bytes(), names@[mid as int].spec_bytes(), key.spec_bytes());
                    }
                }
            }
            low = mid + 1;
        } else {
            proof {
                assert forall|i: int| mid <= i < names.len()
                    implies byte_lt(key.spec_bytes(), #[trigger] names@[i].spec_bytes()) by {
                    if mid < i < high {
                        byte_lt_transitive(key.spec_bytes(), names@[mid as int].spec_bytes(), names@[i].spec_bytes());
                    }
                }
            }
            high = mid;
        }
    }
    proof {
        assert forall|i: int| 0 <= i < names.len()
            implies (#[trigger] names@[i].spec_bytes()) != key.spec_bytes() by {
            if i < low { byte_lt_strict(names@[i].spec_bytes(), key.spec_bytes()); }
            else { byte_lt_strict(key.spec_bytes(), names@[i].spec_bytes()); }
        }
    }
    None
}

/// Complete typed keys belonging to one source, independent of input order/origin.
pub open spec fn source_edge_keys(edges: Seq<UnionEdge>, source: Seq<u8>) -> Set<EdgeKey> {
    union_edge_keys(edges).to_set().filter(|key: EdgeKey| key.0 == source)
}

pub open spec fn source_names_present(names: Seq<&str>, edges: Seq<UnionEdge>) -> bool {
    forall|i: int| 0 <= i < edges.len()
        ==> name_members(names).contains((#[trigger] edges[i]).edge.from_bytes())
}

#[verifier::opaque]
pub open spec fn source_row_matches(row: Seq<&Edge>, edges: Seq<UnionEdge>, source: Seq<u8>) -> bool {
    ordered_edges(row)
        && reference_edge_keys(row).to_set() == source_edge_keys(edges, source)
        && reference_edge_keys(row).no_duplicates()
        && row.len() == source_edge_keys(edges, source).len()
}

spec fn bucket_keys(buckets: Map<usize, BTreeSet<&Edge>>, at: usize) -> Set<EdgeKey> {
    if buckets.contains_key(at) { buckets[at]@.map(|edge: &Edge| edge.key()) }
    else { Set::empty() }
}

proof fn source_keys_push(edges: Seq<UnionEdge>, next: UnionEdge, source: Seq<u8>)
    ensures source_edge_keys(edges.push(next), source)
        == if next.edge.from_bytes() == source {
            source_edge_keys(edges, source).insert(next.edge.key())
        } else { source_edge_keys(edges, source) },
{
    assert(union_edge_keys(edges.push(next)) =~= union_edge_keys(edges).push(next.edge.key()));
    union_edge_keys(edges).lemma_push_to_set_commute(next.edge.key());
    assert(union_edge_keys(edges).push(next.edge.key()).to_set()
        =~= union_edge_keys(edges).to_set().insert(next.edge.key()));
    assert(source_edge_keys(edges.push(next), source) =~= if next.edge.from_bytes() == source {
        source_edge_keys(edges, source).insert(next.edge.key())
    } else { source_edge_keys(edges, source) });
}

proof fn ordered_reference_count(row: Seq<&Edge>)
    requires ordered_edges(row),
    ensures reference_edge_keys(row).no_duplicates(),
        reference_edge_keys(row).to_set().len() == row.len(),
{
    reveal(ordered_edges);
    assert forall|i: int, j: int| 0 <= i < j < row.len()
        implies reference_edge_keys(row)[i] != reference_edge_keys(row)[j] by {
        less_keys_differ(row[i], row[j]);
    }
    reference_edge_keys(row).unique_seq_to_set();
}

/// Group arbitrary supplied edges into exact sorted rows in the supplied node order.
pub fn source_rows<'a>(names: &[&str], edges: &'a [UnionEdge]) -> (out: Option<Vec<Vec<&'a Edge>>>)
    requires ordered_names(names@),
    ensures out.is_some() == source_names_present(names@, edges@),
        match out {
            Some(rows) => rows.len() == names.len()
                && forall|i: int| 0 <= i < rows.len()
                    ==> source_row_matches(#[trigger] rows[i]@, edges@, names@[i].spec_bytes()),
            None => true,
        },
{
    broadcast use {name_members_membership};
    proof {
        edge_obeys_cmp();
        broadcast use vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp::<usize>());
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        assert(vstd::laws_cmp::obeys_cmp::<&Edge>());
    }
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut buckets: BTreeMap<usize, BTreeSet<&Edge>> = BTreeMap::new();
    let mut end: usize = 0;
    while end < edges.len()
        invariant vstd::std_specs::btree::btree_map_inv(&buckets),
            forall|k: usize| buckets@.contains_key(k) ==> vstd::std_specs::btree::btree_set_inv(&#[trigger] buckets@[k]),
            end <= edges.len(), ordered_names(names@),
            vstd::laws_cmp::obeys_cmp::<usize>(), vstd::laws_cmp::obeys_cmp::<&Edge>(),
            source_names_present(names@, edges@.take(end as int)),
            forall|i: usize| i < names.len() ==> bucket_keys(buckets@, i)
                == source_edge_keys(edges@.take(end as int), #[trigger] names@[i as int].spec_bytes()),
        decreases edges.len() - end,
    {
        let edge = &edges[end].edge;
        let at = match name_index(names, edge.from.as_str()) {
            Some(at) => at,
            None => {
                proof {
                    assert(!name_members(names@).contains(edge.from_bytes()));
                    assert(!source_names_present(names@, edges@));
                }
                return None;
            },
        };
        let ghost old_buckets = buckets@;
        let mut row = match buckets.remove(&at) {
            Some(row) => row,
            None => BTreeSet::new(),
        };
        assert(row@.map(|edge: &Edge| edge.key()) == bucket_keys(old_buckets, at));
        let ghost old_row = row@;
        let inserted = row.insert(edge);
        proof {
            old_row.lemma_set_map_insert_commute(edge, |edge: &Edge| edge.key());
            if !inserted {
                use vstd::std_specs::cmp::OrdSpec;
                let stored = choose|stored: &Edge| old_row.contains(stored)
                    && <&Edge as OrdSpec>::cmp_spec(&edge, &stored) is Equal;
                assert(stored.key() == edge.key());
                old_row.lemma_map_contains(|e: &Edge| e.key(), edge.key());
            }
            assert(row@.map(|edge: &Edge| edge.key())
                == bucket_keys(old_buckets, at).insert(edge.key()));
        }
        buckets.insert(at, row);
        proof {
            assert(edges@.take(end as int + 1) =~= edges@.take(end as int).push(edges@[end as int]));
            name_members_membership(names@, edge.from_bytes());
            assert(names@[at as int].spec_bytes() == edge.from_bytes());
            assert(name_members(names@).contains(edge.from_bytes()));
            assert forall|i: usize| i < names.len() implies bucket_keys(buckets@, i)
                == source_edge_keys(edges@.take(end as int + 1), #[trigger] names@[i as int].spec_bytes()) by {
                source_keys_push(edges@.take(end as int), edges@[end as int], names@[i as int].spec_bytes());
                if i != at {
                    if i < at {
                        byte_lt_strict(names@[i as int].spec_bytes(), names@[at as int].spec_bytes());
                    } else {
                        byte_lt_strict(names@[at as int].spec_bytes(), names@[i as int].spec_bytes());
                    }
                    assert(names@[i as int].spec_bytes() != edge.from_bytes());
                }
            }
        }
        end += 1;
    }
    assert(edges@.take(end as int) =~= edges@);
    let mut rows: Vec<Vec<&Edge>> = Vec::with_capacity(names.len());
    let mut at: usize = 0;
    while at < names.len()
        invariant vstd::std_specs::btree::btree_map_inv(&buckets),
            forall|k: usize| buckets@.contains_key(k) ==> vstd::std_specs::btree::btree_set_inv(&#[trigger] buckets@[k]),
            at <= names.len(), rows.len() == at,
            vstd::laws_cmp::obeys_cmp::<usize>(),
            source_names_present(names@, edges@),
            forall|i: usize| i < names.len() ==> bucket_keys(buckets@, i)
                == source_edge_keys(edges@, #[trigger] names@[i as int].spec_bytes()),
            forall|i: int| 0 <= i < rows.len()
                ==> source_row_matches(#[trigger] rows@[i]@, edges@, names@[i].spec_bytes()),
        decreases names.len() - at,
    {
        let row = match buckets.get(&at) {
            Some(bucket) => {
                let row = edge_inventory(bucket);
                proof {
                    reveal(ordered_edges);
                    assert(ordered_edges(row@));
                    row@.lemma_to_set_map_commutes(|edge: &Edge| edge.key());
                    assert(reference_edge_keys(row@).to_set() == bucket_keys(buckets@, at));
                }
                row
            },
            None => {
                let row: Vec<&Edge> = Vec::new();
                proof {
                    reveal(ordered_edges);
                    assert(reference_edge_keys(row@).to_set() =~= Set::<EdgeKey>::empty());
                    assert(reference_edge_keys(row@).to_set() == bucket_keys(buckets@, at));
                }
                row
            },
        };
        proof {
            ordered_reference_count(row@);
            reveal(source_row_matches);
            assert(source_row_matches(row@, edges@, names@[at as int].spec_bytes()));
        }
        rows.push(row);
        at += 1;
    }
    Some(rows)
}

pub open spec fn row_names_present(names: Seq<&str>, keys: Seq<&str>) -> bool {
    forall|slot: int| 0 <= slot < keys.len()
        ==> name_members(names).contains(#[trigger] keys[slot].spec_bytes())
}

pub open spec fn name_indices_match(names: Seq<&str>, keys: Seq<&str>, indices: Seq<usize>) -> bool {
    indices.len() == keys.len()
        && forall|slot: int| 0 <= slot < keys.len() ==> {
            let index = #[trigger] indices[slot];
            index < names.len() && names[index as int].spec_bytes() == keys[slot].spec_bytes()
        }
}

pub open spec fn graph_names_present(
    names: Seq<&str>, rows: Seq<Vec<&str>>, roots: Seq<&str>,
) -> bool {
    rows.len() == names.len()
        && (forall|row: int| 0 <= row < rows.len()
            ==> row_names_present(names, #[trigger] rows[row]@))
        && row_names_present(names, roots)
}

pub struct NameIndices {
    pub rows: Vec<Vec<usize>>,
    pub roots: Vec<usize>,
}

fn index_name_row(names: &[&str], keys: &[&str]) -> (out: Option<Vec<usize>>)
    requires ordered_names(names@),
    ensures out.is_some() == row_names_present(names@, keys@),
        match out {
            Some(indices) => name_indices_match(names@, keys@, indices@),
            None => true,
        },
{
    broadcast use {name_members_membership};
    let mut indices: Vec<usize> = Vec::new();
    let mut slot: usize = 0;
    while slot < keys.len()
        invariant slot <= keys.len(), ordered_names(names@), indices.len() == slot,
            name_indices_match(names@, keys@.take(slot as int), indices@),
            row_names_present(names@, keys@.take(slot as int)),
        decreases keys.len() - slot,
    {
        let index = name_index(names, keys[slot]);
        match index {
            Some(index) => {
                proof { name_members_membership(names@, keys@[slot as int].spec_bytes()); }
                assert(names@[index as int].spec_bytes() == keys@[slot as int].spec_bytes());
                assert(name_members(names@).contains(keys@[slot as int].spec_bytes()));
                indices.push(index);
            },
            None => {
                assert(!name_members(names@).contains(keys@[slot as int].spec_bytes()));
                assert(!row_names_present(names@, keys@));
                return None;
            },
        }
        slot += 1;
    }
    assert(keys@.take(slot as int) =~= keys@);
    Some(indices)
}

/// Preserve every supplied adjacency slot and seed position, or reject a missing name.
pub fn index_names(names: &[&str], rows: &[Vec<&str>], roots: &[&str]) -> (out: Option<NameIndices>)
    requires ordered_names(names@),
    ensures
        out.is_some() == graph_names_present(names@, rows@, roots@),
        match out {
            Some(mapped) => mapped.rows.len() == rows.len()
                && valid_graph(mapped.rows@)
                && (forall|row: int| 0 <= row < rows.len()
                    ==> name_indices_match(names@, rows@[row]@, #[trigger] mapped.rows@[row]@))
                && name_indices_match(names@, roots@, mapped.roots@),
            None => true,
        },
{
    if rows.len() != names.len() { return None; }
    let mut mapped: Vec<Vec<usize>> = Vec::new();
    let mut row: usize = 0;
    while row < rows.len()
        invariant row <= rows.len(), rows.len() == names.len(), ordered_names(names@),
            mapped.len() == row,
            forall|r: int| 0 <= r < row
                ==> name_indices_match(names@, rows@[r]@, #[trigger] mapped@[r]@),
            forall|r: int| 0 <= r < row ==> row_names_present(names@, #[trigger] rows@[r]@),
        decreases rows.len() - row,
    {
        let indices = index_name_row(names, &rows[row]);
        match indices {
            Some(indices) => { mapped.push(indices); },
            None => {
                assert(!graph_names_present(names@, rows@, roots@));
                return None;
            },
        }
        row += 1;
    }
    let root_indices = index_name_row(names, roots);
    match root_indices {
        Some(root_indices) => {
            assert(valid_graph(mapped@)) by {
                assert forall|r: int, slot: int| 0 <= r < mapped.len() && 0 <= slot < mapped@[r].len()
                    implies (#[trigger] mapped@[r]@[slot]) < mapped.len() by {}
            }
            Some(NameIndices { rows: mapped, roots: root_indices })
        },
        None => None,
    }
}

pub open spec fn edge_names_present(
    names: Seq<&str>, rows: Seq<Vec<&Edge>>, roots: Seq<&str>,
) -> bool {
    rows.len() == names.len()
        && (forall|row: int, slot: int| 0 <= row < rows.len() && 0 <= slot < rows[row].len()
            ==> name_members(names).contains(#[trigger] rows[row]@[slot].to_bytes()))
        && row_names_present(names, roots)
}

pub open spec fn edge_indices_match(
    names: Seq<&str>, edges: Seq<&Edge>, indices: Seq<usize>,
) -> bool {
    indices.len() == edges.len()
        && forall|slot: int| 0 <= slot < edges.len() ==> {
            let index = #[trigger] indices[slot];
            index < names.len() && names[index as int].spec_bytes() == edges[slot].to_bytes()
        }
}

fn target_name_rows<'a>(rows: &[Vec<&'a Edge>]) -> (out: Vec<Vec<&'a str>>)
    ensures out.len() == rows.len(),
        forall|row: int| 0 <= row < rows.len() ==> {
            let names = #[trigger] out@[row];
            names.len() == rows@[row].len()
                && forall|slot: int| 0 <= slot < names.len()
                    ==> (#[trigger] names@[slot]).spec_bytes() == rows@[row]@[slot].to_bytes()
        },
{
    let mut out: Vec<Vec<&str>> = Vec::with_capacity(rows.len());
    let mut row: usize = 0;
    while row < rows.len()
        invariant row <= rows.len(), out.len() == row,
            forall|r: int| 0 <= r < row ==> {
                let names = #[trigger] out@[r];
                names.len() == rows@[r].len()
                    && forall|slot: int| 0 <= slot < names.len()
                        ==> (#[trigger] names@[slot]).spec_bytes() == rows@[r]@[slot].to_bytes()
            },
        decreases rows.len() - row,
    {
        let edges = &rows[row];
        let mut names: Vec<&str> = Vec::with_capacity(edges.len());
        let mut slot: usize = 0;
        while slot < edges.len()
            invariant slot <= edges.len(), names.len() == slot,
                edges@ == rows@[row as int]@,
                forall|s: int| 0 <= s < slot
                    ==> (#[trigger] names@[s]).spec_bytes() == edges@[s].to_bytes(),
            decreases edges.len() - slot,
        {
            names.push(edges[slot].to.as_str());
            slot += 1;
        }
        out.push(names);
        row += 1;
    }
    out
}

/// Map the actual typed edge rows without omitting or reordering any target slot.
pub fn index_edges(names: &[&str], rows: &[Vec<&Edge>], roots: &[&str]) -> (out: Option<NameIndices>)
    requires ordered_names(names@),
    ensures out.is_some() == edge_names_present(names@, rows@, roots@),
        match out {
            Some(mapped) => mapped.rows.len() == rows.len() && valid_graph(mapped.rows@)
                && (forall|row: int| 0 <= row < rows.len()
                    ==> edge_indices_match(names@, rows@[row]@, #[trigger] mapped.rows@[row]@))
                && name_indices_match(names@, roots@, mapped.roots@),
            None => true,
        },
{
    broadcast use {name_members_membership};
    let targets = target_name_rows(rows);
    proof {
        if graph_names_present(names@, targets@, roots@) {
            assert forall|r: int, s: int| 0 <= r < rows.len() && 0 <= s < rows@[r].len()
                implies name_members(names@).contains(#[trigger] rows@[r]@[s].to_bytes()) by {
                assert(row_names_present(names@, targets@[r]@));
                assert(targets@[r]@[s].spec_bytes() == rows@[r]@[s].to_bytes());
            }
        }
        if edge_names_present(names@, rows@, roots@) {
            assert forall|r: int| 0 <= r < targets.len()
                implies row_names_present(names@, #[trigger] targets@[r]@) by {
                assert forall|s: int| 0 <= s < targets@[r].len()
                    implies name_members(names@).contains(#[trigger] targets@[r]@[s].spec_bytes()) by {
                    assert(targets@[r]@[s].spec_bytes() == rows@[r]@[s].to_bytes());
                }
            }
        }
        assert(graph_names_present(names@, targets@, roots@)
            == edge_names_present(names@, rows@, roots@));
    }
    let out = index_names(names, &targets, roots);
    proof {
        if let Some(mapped) = &out {
            assert forall|r: int| 0 <= r < rows.len()
                implies edge_indices_match(names@, rows@[r]@, #[trigger] mapped.rows@[r]@) by {
                assert(name_indices_match(names@, targets@[r]@, mapped.rows@[r]@));
                assert forall|s: int| 0 <= s < rows@[r].len() implies {
                    let index = #[trigger] mapped.rows@[r]@[s];
                    index < names.len() && names@[index as int].spec_bytes() == rows@[r]@[s].to_bytes()
                } by {
                    assert(targets@[r]@[s].spec_bytes() == rows@[r]@[s].to_bytes());
                }
            }
        }
    }
    out
}

pub struct Search {
    /// The graph size denotes an unreachable node; all other values are hop counts.
    pub distances: Vec<usize>,
    /// Source node and adjacency slot, preserving parallel edge identity.
    pub parents: Vec<Option<(usize, usize)>>,
    pub order: Vec<usize>,
}

/// First discovery owns a node permanently. Slots are examined in their supplied
/// order; previously seen targets leave all three state sequences unchanged.
pub open spec fn discovery(
    g: Seq<Vec<usize>>, node: usize, slot: int,
    d: Seq<usize>, p: Seq<Option<(usize, usize)>>, q: Seq<usize>,
) -> (Seq<usize>, Seq<Option<(usize, usize)>>, Seq<usize>) {
    if node < g.len() && 0 <= slot < g[node as int].len() && node < d.len() {
        let target = g[node as int]@[slot];
        if target < d.len() && target < p.len() && d[target as int] == g.len()
            && d[node as int] < usize::MAX
        {
            (d.update(target as int, (d[node as int] + 1) as usize),
                p.update(target as int, Some((node, slot as usize))), q.push(target))
        } else { (d, p, q) }
    } else { (d, p, q) }
}

#[verifier::opaque]
pub open spec fn ordered_slots(
    g: Seq<Vec<usize>>, node: usize, slot: int,
    d: Seq<usize>, p: Seq<Option<(usize, usize)>>, q: Seq<usize>,
) -> (Seq<usize>, Seq<Option<(usize, usize)>>, Seq<usize>)
    decreases if node < g.len() { g[node as int].len() - slot } else { 0 },
{
    if node < g.len() && 0 <= slot < g[node as int].len() {
        let next = discovery(g, node, slot, d, p, q);
        ordered_slots(g, node, slot + 1, next.0, next.1, next.2)
    } else { (d, p, q) }
}

#[verifier::opaque]
pub open spec fn fifo_nodes(
    g: Seq<Vec<usize>>, front: int,
    d: Seq<usize>, p: Seq<Option<(usize, usize)>>, q: Seq<usize>,
) -> (Seq<usize>, Seq<Option<(usize, usize)>>, Seq<usize>)
    decreases g.len() - front,
{
    if 0 <= front < g.len() && front < q.len() {
        let next = ordered_slots(g, q[front], 0, d, p, q);
        fifo_nodes(g, front + 1, next.0, next.1, next.2)
    } else { (d, p, q) }
}

/// Only the seed is discovered initially; every other distance is the sentinel.
pub open spec fn initial_state(n: nat, root: usize)
    -> (Seq<usize>, Seq<Option<(usize, usize)>>, Seq<usize>)
{
    (Seq::new(n, |i: int| if i == root { 0usize } else { n as usize }),
        Seq::new(n, |i: int| None), seq![root])
}

/// A deterministic reference contract: FIFO nodes, ordered adjacency slots and
/// immutable first predecessors. The bound is the number of distinct nodes;
/// the executable traversal separately proves it never leaves queued work out.
pub open spec fn fifo(g: Seq<Vec<usize>>, root: usize)
    -> (Seq<usize>, Seq<Option<(usize, usize)>>, Seq<usize>)
{
    if root < g.len() && g.len() <= usize::MAX {
        let start = initial_state(g.len(), root);
        fifo_nodes(g, 0, start.0, start.1, start.2)
    } else { (Seq::empty(), Seq::empty(), Seq::empty()) }
}

proof fn ordered_slot_step(
    g: Seq<Vec<usize>>, node: usize, slot: int,
    d: Seq<usize>, p: Seq<Option<(usize, usize)>>, q: Seq<usize>,
)
    requires node < g.len(), 0 <= slot < g[node as int].len(),
    ensures ordered_slots(g, node, slot, d, p, q) == {
        let next = discovery(g, node, slot, d, p, q);
        ordered_slots(g, node, slot + 1, next.0, next.1, next.2)
    },
{
    reveal(ordered_slots);
}

pub open spec fn valid_graph(g: Seq<Vec<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len()
        ==> (#[trigger] g[u]@[k]) < g.len()
}

pub open spec fn walk(g: Seq<Vec<usize>>, w: Seq<usize>) -> bool {
    w.len() > 0
        && (forall|i: int| 0 <= i < w.len() ==> (#[trigger] w[i]) < g.len())
        && (forall|i: int| 0 <= i < w.len() - 1
            ==> (#[trigger] g[w[i] as int])@.contains(w[i + 1]))
}

pub open spec fn tree(
    g: Seq<Vec<usize>>, root: usize, d: Seq<usize>, p: Seq<Option<(usize, usize)>>,
) -> bool {
    root < g.len() && d.len() == g.len() && p.len() == g.len()
        && d[root as int] == 0 && p[root as int].is_none()
        && (forall|v: int| 0 <= v < g.len() ==> (#[trigger] d[v]) <= g.len())
        && forall|v: int| #![trigger p[v]] 0 <= v < g.len() ==> (
            if d[v] == g.len() { p[v].is_none() }
                else if v != root {
                    p[v].is_some() && {
                        let (u, k) = p[v].unwrap();
                        u < g.len() && k < g[u as int].len() && g[u as int]@[k as int] == v
                            && d[u as int] < d[v] && d[v] == d[u as int] + 1
                    }
                } else { true }
        )
}

pub open spec fn queue_state(
    g: Seq<Vec<usize>>, root: usize, d: Seq<usize>, p: Seq<Option<(usize, usize)>>,
    q: Seq<usize>,
) -> bool {
    tree(g, root, d, p) && q.len() > 0 && q[0] == root && q.no_duplicates()
        && (forall|i: int| 0 <= i < q.len() ==> (
            (#[trigger] q[i]) < g.len() && d[q[i] as int] < g.len() && d[q[i] as int] <= i
        ))
        && (forall|v: int| 0 <= v < g.len()
            ==> ((#[trigger] d[v]) < g.len() <==> q.contains(v as usize)))
        && (forall|i: int, j: int| 0 <= i <= j < q.len()
            ==> d[#[trigger] q[i] as int] <= d[#[trigger] q[j] as int])
}

pub open spec fn processed(
    g: Seq<Vec<usize>>, d: Seq<usize>, q: Seq<usize>, front: int, slot: int,
) -> bool {
    forall|i: int, k: int| 0 <= i < q.len() && 0 <= k < g[q[i] as int].len()
        && (i < front || (i == front && k < slot)) ==> {
            let v = (#[trigger] g[q[i] as int]@[k]);
            d[v as int] < g.len() && d[v as int] <= d[q[i] as int] + 1
        }
}

pub proof fn bounded_queue(q: Seq<usize>, n: usize)
    requires q.no_duplicates(), forall|i: int| 0 <= i < q.len() ==> (#[trigger] q[i]) < n,
    ensures q.len() <= n,
{
    use vstd::set_lib::FiniteRange;
    q.unique_seq_to_set();
    vstd::set_lib::range_set_properties::<usize>(0, n);
    assert(q.to_set().subset_of(usize::range_set(0, n))) by {
        assert forall|v: usize| q.to_set().contains(v) implies usize::range_set(0, n).contains(v) by {
            let i = choose|i: int| 0 <= i < q.len() && q[i] == v;
        }
    }
    vstd::set_lib::lemma_len_subset(q.to_set(), usize::range_set(0, n));
}

/// A finite predecessor chain supplies an actual path of the recorded length.
pub proof fn tree_path(
    g: Seq<Vec<usize>>, root: usize, d: Seq<usize>, p: Seq<Option<(usize, usize)>>, v: usize,
) -> (w: Seq<usize>)
    requires tree(g, root, d, p), v < g.len(), d[v as int] < g.len(),
    ensures walk(g, w), w[0] == root, w.last() == v, w.len() == d[v as int] + 1,
    decreases d[v as int],
{
    if v == root {
        seq![root]
    } else {
        let (u, k) = p[v as int].unwrap();
        let prefix = tree_path(g, root, d, p, u);
        let w = prefix.push(v);
        assert forall|i: int| 0 <= i < w.len() - 1
            implies (#[trigger] g[w[i] as int])@.contains(w[i + 1]) by {
            if i == prefix.len() - 1 {
                assert(g[u as int]@[k as int] == v);
            }
        }
        w
    }
}

pub open spec fn closed(g: Seq<Vec<usize>>, d: Seq<usize>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && d[u] < g.len() && 0 <= k < g[u].len()
        ==> {
            let v = (#[trigger] g[u]@[k]);
            d[v as int] < g.len() && d[v as int] <= d[u] + 1
        }
}

/// Edge closure gives reachability completeness and a lower bound for every walk.
pub proof fn walk_bound(g: Seq<Vec<usize>>, d: Seq<usize>, root: usize, w: Seq<usize>)
    requires valid_graph(g), d.len() == g.len(), root < g.len(), d[root as int] == 0,
        closed(g, d), walk(g, w), w[0] == root,
    ensures d[w.last() as int] < g.len(), d[w.last() as int] <= w.len() - 1,
    decreases w.len(),
{
    if w.len() > 1 {
        let prefix = w.drop_last();
        assert(walk(g, prefix));
        walk_bound(g, d, root, prefix);
        let u = prefix.last();
        let v = w.last();
        let k = choose|k: int| 0 <= k < g[u as int].len() && g[u as int]@[k] == v;
        assert(d[v as int] <= d[u as int] + 1);
    }
}

#[verifier::opaque]
pub open spec fn complete(g: Seq<Vec<usize>>, root: usize, s: Search) -> bool {
    queue_state(g, root, s.distances@, s.parents@, s.order@)
        && closed(g, s.distances@)
        && (forall|v: usize| v < g.len() ==> (
            s.distances@[v as int] < g.len() <==>
                exists|w: Seq<usize>| walk(g, w) && w[0] == root && w.last() == v
        ))
        && (forall|w: Seq<usize>| walk(g, w) && w[0] == root
            ==> s.distances@[w.last() as int] <= w.len() - 1)
}

/// Validate once before traversing several roots of the same immutable graph.
pub fn valid_indices(g: &[Vec<usize>]) -> (valid: bool)
    ensures valid == valid_graph(g@),
{
    let n = g.len();
    let mut u = 0;
    while u < n
        invariant n == g.len(), u <= n,
            forall|i: int, k: int| 0 <= i < u && 0 <= k < g[i].len()
                ==> (#[trigger] g[i]@[k]) < n,
        decreases n - u,
    {
        let mut k = 0;
        while k < g[u].len()
            invariant n == g.len(), u < n, k <= g[u as int].len(),
                forall|i: int, j: int| 0 <= i < u && 0 <= j < g[i].len()
                    ==> (#[trigger] g[i]@[j]) < n,
                forall|j: int| 0 <= j < k ==> (#[trigger] g[u as int]@[j]) < n,
            decreases g[u as int].len() - k,
        {
            if g[u][k] >= n { return false; }
            k += 1;
        }
        u += 1;
    }
    true
}

proof fn tree_after_discovery(g: Seq<Vec<usize>>, root: usize, before: Seq<usize>,
    parents: Seq<Option<(usize, usize)>>, node: usize, slot: usize, target: usize, depth: usize)
    requires tree(g, root, before, parents), node < g.len(), target < g.len(),
        slot < g[node as int].len(), g[node as int]@[slot as int] == target,
        before[target as int] == g.len(), before[node as int] + 1 == depth, depth < g.len(),
    ensures tree(g, root, before.update(target as int, depth), parents.update(target as int, Some((node, slot)))),
{
    let after = before.update(target as int, depth);
    let updated = parents.update(target as int, Some((node, slot)));
    assert forall|v: int| 0 <= v < g.len() && v != root && after[v] < g.len() implies {
        let parent = (#[trigger] updated[v]);
        &&& parent is Some
        &&& parent->Some_0.0 < g.len()
        &&& parent->Some_0.1 < g[parent->Some_0.0 as int].len()
        &&& g[parent->Some_0.0 as int]@[parent->Some_0.1 as int] == v
        &&& after[parent->Some_0.0 as int] < after[v]
        &&& after[v] == after[parent->Some_0.0 as int] + 1
    } by {
        if v != target {
            let u = parents[v].unwrap().0;
            assert(before[u as int] < before[v]);
            assert(u != target);
        }
    }
}
proof fn queue_after_discovery(g: Seq<Vec<usize>>, root: usize, old_d: Seq<usize>,
    old_p: Seq<Option<(usize, usize)>>, old_q: Seq<usize>, front: int, slot: int, v: usize, depth: usize)
    requires queue_state(g,root,old_d,old_p,old_q), valid_graph(g), 0 <= front < old_q.len(),
        0 <= slot < g[old_q[front] as int].len(), v == g[old_q[front] as int]@[slot], v < g.len(),
        old_d[v as int] == g.len(), depth == old_d[old_q[front] as int] + 1, depth < g.len(), depth <= old_q.len(),
        forall|i: int| 0 <= i < old_q.len() ==> old_d[#[trigger] old_q[i] as int] <= old_d[old_q[front] as int] + 1,
        processed(g,old_d,old_q,front,slot),
    ensures ({
        let d = old_d.update(v as int, depth);
        let p = old_p.update(v as int, Some((old_q[front],slot as usize)));
        let q = old_q.push(v);
        &&& queue_state(g,root,d,p,q)
        &&& processed(g,d,q,front,slot)
        &&& forall|i: int| 0 <= i < q.len() ==> d[#[trigger] q[i] as int] <= d[q[front] as int] + 1
    }),
{
    let n = g.len();
    let node = old_q[front];
    let d = old_d.update(v as int, depth);
    let p = old_p.update(v as int, Some((node, slot as usize)));
    let q = old_q.push(v);
    assert(q.no_duplicates());
    tree_after_discovery(g, root, old_d, old_p, node, slot as usize, v, depth);
    assert forall|i: int| 0 <= i < q.len() implies (
        (#[trigger] q[i]) < n && d[q[i] as int] < n && d[q[i] as int] <= i
    ) by {
        if i < old_q.len() { assert(old_q[i] != v); }
    }
    assert forall|x: int| 0 <= x < n implies
        ((#[trigger] d[x]) < n <==> q.contains(x as usize)) by {
        vstd::seq_lib::lemma_seq_contains_after_push(old_q, v, x as usize);
        if x != v { assert(d[x] == old_d[x]); }
    }
    assert forall|i: int, j: int| 0 <= i <= j < q.len()
        implies d[#[trigger] q[i] as int] <= d[#[trigger] q[j] as int] by {
        if j < old_q.len() { assert(old_q[i] != v && old_q[j] != v); }
        else if i < old_q.len() { assert(old_q[i] != v); }
    }
    assert(processed(g, d, q, front as int, slot as int));
}

proof fn processed_next_slot(g: Seq<Vec<usize>>, d: Seq<usize>, q: Seq<usize>, front: int, slot: int)
    requires 0 <= front < q.len(), 0 <= slot < g[q[front] as int].len(),
        processed(g, d, q, front, slot),
        d[g[q[front] as int]@[slot] as int] < g.len(),
        d[g[q[front] as int]@[slot] as int] <= d[q[front] as int] + 1,
    ensures processed(g, d, q, front, slot + 1),
{
    assert forall|i: int, k: int| 0 <= i < q.len() && 0 <= k < g[q[i] as int].len()
        && (i < front || (i == front && k < slot + 1)) implies {
            let target = (#[trigger] g[q[i] as int]@[k]);
            d[target as int] < g.len() && d[target as int] <= d[q[i] as int] + 1
        } by {
        if i == front && k == slot {} else { assert(i < front || (i == front && k < slot)); }
    }
}

/// One adjacency transition, separated from loop bookkeeping for local proofs.
fn expand_edge(
    g: &[Vec<usize>], _root: usize, d: &mut Vec<usize>,
    p: &mut Vec<Option<(usize, usize)>>, q: &mut Vec<usize>, front: usize, slot: usize,
)
    requires
        valid_graph(g@), queue_state(g@, _root, old(d)@, old(p)@, old(q)@),
        front < old(q).len(), slot < g[old(q)@[front as int] as int].len(),
        forall|i: int| 0 <= i < old(q).len()
            ==> old(d)@[#[trigger] old(q)@[i] as int] <= old(d)@[old(q)@[front as int] as int] + 1,
        processed(g@, old(d)@, old(q)@, front as int, slot as int),
    ensures
        queue_state(g@, _root, final(d)@, final(p)@, final(q)@), final(q).len() <= g.len(), front < final(q).len(),
        (final(d)@, final(p)@, final(q)@) == discovery(g@, old(q)@[front as int], slot as int,
            old(d)@, old(p)@, old(q)@),
        final(q)@[front as int] == old(q)@[front as int],
        forall|i: int| 0 <= i < final(q).len()
            ==> final(d)@[#[trigger] final(q)@[i] as int] <= final(d)@[final(q)@[front as int] as int] + 1,
        processed(g@, final(d)@, final(q)@, front as int, slot as int + 1),
{
    let n = g.len();
    let node = q[front];
    let v = g[node][slot];
    if d[v] == n {
        let ghost old_d = d@;
        let ghost old_p = p@;
        let ghost old_q = q@;
        proof {
            assert(!q@.contains(v));
            bounded_queue(q@.push(v), n);
        }
        let depth = d[node] + 1;
        d[v] = depth;
        p[v] = Some((node, slot));
        q.push(v);
        proof {
            assert(depth < n);
            queue_after_discovery(g@, _root, old_d, old_p, old_q, front as int, slot as int, v, depth);
        }
    }
    proof {
        bounded_queue(q@, n);
        assert(q@[front as int] == node);
        assert(d[v as int] < n);
        assert(d[v as int] <= d[node as int] + 1) by {
            if old(d)@[v as int] != n { assert(old(q)@.contains(v)); }
        }
        processed_next_slot(g@, d@, q@, front as int, slot as int);
    }
}

proof fn search_is_complete(g: Seq<Vec<usize>>, root: usize, search: Search)
    requires g.len() <= usize::MAX, valid_graph(g), queue_state(g, root, search.distances@, search.parents@, search.order@),
        processed(g,search.distances@,search.order@,search.order.len() as int,0),
    ensures complete(g,root,search),
{
    reveal(complete);
    let d = search.distances@;
    let p = search.parents@;
    let q = search.order@;
    let n = g.len();
    assert(closed(g, d)) by {
        assert forall|u: int, k: int| 0 <= u < n && d[u] < n && 0 <= k < g[u].len()
            implies {
                let v = (#[trigger] g[u]@[k]);
                d[v as int] < n && d[v as int] <= d[u] + 1
            } by {
            assert(q.contains(u as usize));
            let i = choose|i: int| 0 <= i < q.len() && q[i] == u as usize;
            assert(q[i] == u && i < q.len());
            assert(g[q[i] as int]@[k] == g[u]@[k]);
            assert(d[g[q[i] as int]@[k] as int] < n);
        }
    }
    assert forall|v: usize| v < n implies (
        d[v as int] < n <==> exists|w: Seq<usize>| walk(g, w) && w[0] == root && w.last() == v
    ) by {
        if d[v as int] < n {
            let w = tree_path(g, root, d, p, v);
        } else if exists|w: Seq<usize>| walk(g, w) && w[0] == root && w.last() == v {
            let w = choose|w: Seq<usize>| walk(g, w) && w[0] == root && w.last() == v;
            walk_bound(g, d, root, w);
        }
    }
    assert forall|w: Seq<usize>| walk(g, w) && w[0] == root
        implies d[w.last() as int] <= w.len() - 1 by {
        walk_bound(g, d, root, w);
    }
}

/// FIFO traversal of explicitly validated immutable adjacency. The caller must
/// establish valid_indices once; an out-of-range root is rejected here.
pub fn breadth_first(g: &[Vec<usize>], root: usize) -> (result: Option<Search>)
    requires valid_graph(g@),
    ensures
        result.is_some() == (root < g.len()),
        result.is_some() ==> complete(g@, root, result.unwrap()),
        result.is_some() ==> {
            let search = result.unwrap();
            (search.distances@, search.parents@, search.order@) == fifo(g@, root)
        },
{
    let n = g.len();
    if root >= n { return None; }
    let mut d: Vec<usize> = Vec::new();
    let mut p: Vec<Option<(usize, usize)>> = Vec::new();
    while d.len() < n
        invariant n == g.len(), root < n, valid_graph(g@),
            d.len() <= n, p.len() == d.len(),
            forall|i: int| 0 <= i < d.len() ==> (#[trigger] d[i]) == n && p[i].is_none(),
        decreases n - d.len(),
    {
        d.push(n);
        p.push(None);
    }
    proof { assert(p[root as int].is_none()) by { assert(d[root as int] == n); } }
    d[root] = 0;
    let mut q = Vec::new();
    q.push(root);
    proof {
        assert(q@ == seq![root]);
        assert(d.len() == g.len() && p.len() == g.len());
        assert(d[root as int] == 0 && p[root as int].is_none());
        assert forall|x: int| 0 <= x < n implies
            d[x] == (if x == root { 0usize } else { n }) && p[x].is_none() by {}
        assert forall|x: int| 0 <= x < n implies
            ((#[trigger] d[x]) < n <==> q@.contains(x as usize)) by {
            if x == root { assert(q@[0] == x); }
        }
        assert(tree(g@, root, d@, p@));
        assert(q@.no_duplicates());
        assert forall|i: int| 0 <= i < q.len() implies (
            (#[trigger] q[i]) < n && d[q[i] as int] < n && d[q[i] as int] <= i
        ) by {}
        assert forall|i: int, j: int| 0 <= i <= j < q.len()
            implies d[#[trigger] q[i] as int] <= d[#[trigger] q[j] as int] by {}
        assert(queue_state(g@, root, d@, p@, q@));
        assert(g@.len() == n && g@.len() <= usize::MAX);
        let start = initial_state(g@.len(), root);
        assert(d@ =~= start.0);
        assert(p@ =~= start.1);
        assert(q@ == start.2);
        reveal(fifo);
        assert(fifo_nodes(g@, 0, d@, p@, q@) == fifo(g@, root));
    }
    let mut front = 0;
    while front < q.len()
        invariant
            root < n, n == g.len(), valid_graph(g@),
            queue_state(g@, root, d@, p@, q@), front <= q.len(), q.len() <= n,
            front < q.len() ==> (forall|i: int| 0 <= i < q.len()
                ==> d[#[trigger] q[i] as int] <= d[q[front as int] as int] + 1),
            processed(g@, d@, q@, front as int, 0),
            fifo_nodes(g@, front as int, d@, p@, q@) == fifo(g@, root),
        decreases n - front,
    {
        let node = q[front];
        let ghost row_result = ordered_slots(g@, node, 0, d@, p@, q@);
        proof {
            reveal(fifo_nodes);
            assert(fifo_nodes(g@, front as int + 1, row_result.0, row_result.1, row_result.2)
                == fifo(g@, root));
        }
        let mut slot = 0;
        while slot < g[node].len()
            invariant
                root < n, n == g.len(), valid_graph(g@),
                queue_state(g@, root, d@, p@, q@), front < q.len(), q.len() <= n,
                node == q[front as int], slot <= g[node as int].len(),
                forall|i: int| 0 <= i < q.len()
                    ==> d[#[trigger] q[i] as int] <= d[node as int] + 1,
                processed(g@, d@, q@, front as int, slot as int),
                ordered_slots(g@, node, slot as int, d@, p@, q@) == row_result,
                fifo_nodes(g@, front as int + 1, row_result.0, row_result.1, row_result.2)
                    == fifo(g@, root),
            decreases g[node as int].len() - slot,
        {
            proof { ordered_slot_step(g@, node, slot as int, d@, p@, q@); }
            expand_edge(g, root, &mut d, &mut p, &mut q, front, slot);
            slot += 1;
        }
        proof {
            reveal(ordered_slots);
            assert((d@, p@, q@) == row_result);
        }
        front += 1;
    }
    proof {
        reveal(fifo_nodes);
        assert((d@, p@, q@) == fifo(g@, root));

    }
    let search = Search { distances: d, parents: p, order: q };
    proof { search_is_complete(g@,root,search); }
    Some(search)
}

/// Every complete endpoint byte value, independent of kind, origin or duplication.
pub open spec fn endpoint_names(edges: Seq<UnionEdge>) -> Set<Seq<u8>> {
    indexed_keys(edges.len() as int, |_i: int| true, |i: int| edges[i].edge.from_bytes())
        + indexed_keys(edges.len() as int, |_i: int| true, |i: int| edges[i].edge.to_bytes())
}

pub broadcast proof fn endpoint_names_membership(edges: Seq<UnionEdge>, key: Seq<u8>)
    ensures (#[trigger] endpoint_names(edges).contains(key)) <==>
        exists|i: int| 0 <= i < edges.len()
        && ((#[trigger] edges[i]).edge.from_bytes() == key || edges[i].edge.to_bytes() == key),
{
    let selected0 = |_i: int| true;
    let project0 = |i: int| edges[i].edge.from_bytes();
    indexed_key_matches(edges.len() as int, selected0, project0, key);
    let selected1 = |_i: int| true;
    let project1 = |i: int| edges[i].edge.to_bytes();
    indexed_key_matches(edges.len() as int, selected1, project1, key);
    assert(endpoint_names(edges) == indexed_keys(edges.len() as int, selected0, project0) + indexed_keys(edges.len() as int, selected1, project1));
    if indexed_keys(edges.len() as int, selected0, project0).contains(key) {
        let i = choose|i: int| 0 <= i < edges.len() as int && selected0(i) && (#[trigger] project0(i)) == key;
        assert(0 <= i < edges.len()
        && ((edges[i]).edge.from_bytes() == key || edges[i].edge.to_bytes() == key));
    }     else if indexed_keys(edges.len() as int, selected1, project1).contains(key) {
        let i = choose|i: int| 0 <= i < edges.len() as int && selected1(i) && (#[trigger] project1(i)) == key;
        assert(0 <= i < edges.len()
        && ((edges[i]).edge.from_bytes() == key || edges[i].edge.to_bytes() == key));
    } else if exists|i: int| 0 <= i < edges.len()
        && ((#[trigger] edges[i]).edge.from_bytes() == key || edges[i].edge.to_bytes() == key) {
        let i = choose|i: int| 0 <= i < edges.len()
        && ((#[trigger] edges[i]).edge.from_bytes() == key || edges[i].edge.to_bytes() == key);
        if project0(i) == key { assert(0 <= i < edges.len() as int && selected0(i) && (project0(i)) == key); }
        if project1(i) == key { assert(0 <= i < edges.len() as int && selected1(i) && (project1(i)) == key); }
    }
}

proof fn endpoint_names_push(edges: Seq<UnionEdge>, next: UnionEdge)
    ensures endpoint_names(edges.push(next))
        == endpoint_names(edges).insert(next.edge.from_bytes()).insert(next.edge.to_bytes()),
{
    broadcast use {endpoint_names_membership};
    assert forall|key: Seq<u8>| endpoint_names(edges.push(next)).contains(key)
        == endpoint_names(edges).insert(next.edge.from_bytes()).insert(next.edge.to_bytes()).contains(key) by {
        if endpoint_names(edges.push(next)).contains(key) {
            let i = choose|i: int| 0 <= i < edges.push(next).len()
                && (edges.push(next)[i].edge.from_bytes() == key || edges.push(next)[i].edge.to_bytes() == key);
            if i < edges.len() { assert(endpoint_names(edges).contains(key)); }
        }
        if endpoint_names(edges).contains(key) {
            let i = choose|i: int| 0 <= i < edges.len()
                && (edges[i].edge.from_bytes() == key || edges[i].edge.to_bytes() == key);
            assert(edges.push(next)[i] == edges[i]);
        }
        if key == next.edge.from_bytes() || key == next.edge.to_bytes() {
            assert(edges.push(next)[edges.len() as int] == next);
        }
    }
}

/// Extract both actual typed endpoints and supplied roots, then sort and deduplicate.
pub fn graph_names<'a>(edges: &'a [UnionEdge], roots: &[&'a str]) -> (out: Vec<&'a str>)
    ensures ordered_names(out@),
        name_members(out@) == endpoint_names(edges@) + name_members(roots@),
        out.len() == (endpoint_names(edges@) + name_members(roots@)).len(),
        source_names_present(out@, edges@),
{
    broadcast use {name_members_membership, endpoint_names_membership};
    let mut supplied: Vec<&str> = Vec::new();
    let mut at: usize = 0;
    assert(endpoint_names(edges@.take(0)) =~= Set::<Seq<u8>>::empty());
    assert(name_members(supplied@) =~= Set::<Seq<u8>>::empty());
    while at < edges.len()
        invariant at <= edges.len(),
            name_members(supplied@) == endpoint_names(edges@.take(at as int)),
        decreases edges.len() - at,
    {
        let edge = &edges[at].edge;
        let from = edge.from.as_str();
        let to = edge.to.as_str();
        proof {
            endpoint_names_push(edges@.take(at as int), edges@[at as int]);
            assert(edges@.take(at as int + 1) =~= edges@.take(at as int).push(edges@[at as int]));
            name_members_push(supplied@, from);
        }
        supplied.push(from);
        proof { name_members_push(supplied@, to); }
        supplied.push(to);
        at += 1;
    }
    assert(edges@.take(at as int) =~= edges@);
    let mut at: usize = 0;
    assert(name_members(roots@.take(0)) =~= Set::<Seq<u8>>::empty());
    while at < roots.len()
        invariant at <= roots.len(),
            name_members(supplied@) == endpoint_names(edges@) + name_members(roots@.take(at as int)),
        decreases roots.len() - at,
    {
        proof {
            name_members_step(roots@, at as int);
            name_members_push(supplied@, roots@[at as int]);
            assert((endpoint_names(edges@) + name_members(roots@.take(at as int))).insert(roots@[at as int].spec_bytes())
                =~= endpoint_names(edges@) + name_members(roots@.take(at as int + 1)));
        }
        supplied.push(roots[at]);
        at += 1;
    }
    assert(roots@.take(at as int) =~= roots@);
    let out = name_inventory(&supplied);
    assert forall|i: int| 0 <= i < edges.len() implies
        name_members(out@).contains((#[trigger] edges@[i]).edge.from_bytes()) by {
        assert(endpoint_names(edges@).contains(edges@[i].edge.from_bytes()));
    }
    out
}

pub struct Topology<'a> {
    pub names: Vec<&'a str>,
    pub edge_rows: Vec<Vec<&'a Edge>>,
    pub indices: NameIndices,
}

/// Compose exact name admission, typed source grouping and target/root indexing.
pub open spec fn topology_edges(rows: Seq<Vec<&Edge>>) -> Set<Edge> {
    indexed_union(rows.len() as int, |r: int| outgoing_members(rows[r]@))
}

proof fn row_in_topology(rows: Seq<Vec<&Edge>>, r: int)
    requires 0 <= r < rows.len(),
    ensures outgoing_members(rows[r]@).subset_of(topology_edges(rows)),
{
    let project = |k: int| outgoing_members(rows[k]@);
    assert forall|e: Edge| outgoing_members(rows[r]@).contains(e) implies topology_edges(rows).contains(e) by {
        indexed_union_matches(rows.len() as int, project, e);
        assert(project(r).contains(e));
    }
}

proof fn topology_edge_position(rows: Seq<Vec<&Edge>>, edge: Edge) -> (pos: (int, int))
    requires topology_edges(rows).contains(edge),
    ensures 0 <= pos.0 < rows.len(), 0 <= pos.1 < rows[pos.0].len(), *rows[pos.0]@[pos.1] == edge,
{
    let project = |k: int| outgoing_members(rows[k]@);
    indexed_union_matches(rows.len() as int, project, edge);
    let r = choose|k: int| 0 <= k < rows.len() && (#[trigger] project(k)).contains(edge);
    let values = rows[r]@.map_values(|e: &Edge| *e);
    let i = choose|i: int| 0 <= i < values.len() && (#[trigger] values[i]) == edge;
    (r, i)
}

proof fn canonical_source_rows(names: Seq<&str>, rows: Seq<Vec<&Edge>>, edges: Seq<UnionEdge>)
    requires ordered_names(names), rows.len() == names.len(),
        forall|r: int| 0 <= r < rows.len() ==> source_row_matches(#[trigger] rows[r]@, edges, names[r].spec_bytes()),
    ensures canonical_edges(topology_edges(rows)),
{
    reveal(source_row_matches);
    let all = topology_edges(rows);
    assert forall|left: Edge, right: Edge| all.contains(left) && all.contains(right)
        && (#[trigger] left.key()) == (#[trigger] right.key()) implies left == right by {
        let (r, i) = topology_edge_position(rows, left);
        let (s, j) = topology_edge_position(rows, right);
        let a = reference_edge_keys(rows[r]@);
        let b = reference_edge_keys(rows[s]@);
        assert(a[i] == left.key() && b[j] == right.key());
        assert(a.to_set().contains(left.key()) && b.to_set().contains(right.key()));
        assert(names[r].spec_bytes() == left.key().0 && names[s].spec_bytes() == right.key().0);
        if r != s { byte_lt_strict(left.key().0, right.key().0); }
        assert(r == s);
        assert(i == j);
    }
}

/// Every supplied endpoint/root is admitted, so neither internal lookup can fail.
pub fn topology<'a>(edges: &'a [UnionEdge], roots: &[&'a str]) -> (out: Topology<'a>)
    ensures canonical_edges(topology_edges(out.edge_rows@)), ordered_names(out.names@),
        name_members(out.names@) == endpoint_names(edges@) + name_members(roots@),
        out.names.len() == (endpoint_names(edges@) + name_members(roots@)).len(),
        out.edge_rows.len() == out.names.len(),
        forall|row: int| 0 <= row < out.edge_rows.len()
            ==> source_row_matches(#[trigger] out.edge_rows@[row]@, edges@, out.names@[row].spec_bytes()),
        out.indices.rows.len() == out.names.len(),
        valid_graph(out.indices.rows@),
        forall|row: int| 0 <= row < out.edge_rows.len()
            ==> edge_indices_match(out.names@, out.edge_rows@[row]@, #[trigger] out.indices.rows@[row]@),
        name_indices_match(out.names@, roots@, out.indices.roots@),
{
    broadcast use {name_members_membership, endpoint_names_membership};
    let names = graph_names(edges, roots);
    let edge_rows = source_rows(&names, edges).unwrap();
    proof {
        assert forall|row: int, slot: int| 0 <= row < edge_rows.len() && 0 <= slot < edge_rows@[row].len()
            implies name_members(names@).contains(#[trigger] edge_rows@[row]@[slot].to_bytes()) by {
            reveal(source_row_matches);
            let key = edge_rows@[row]@[slot].key();
            assert(reference_edge_keys(edge_rows@[row]@)[slot] == key);
            assert(reference_edge_keys(edge_rows@[row]@).to_set().contains(key));
            assert(union_edge_keys(edges@).to_set().contains(key));
            let at = choose|at: int| 0 <= at < edges.len() && union_edge_keys(edges@)[at] == key;
            assert(edges@[at].edge.key() == key);
            assert(endpoint_names(edges@).contains(edge_rows@[row]@[slot].to_bytes()));
        }
        assert forall|slot: int| 0 <= slot < roots.len()
            implies name_members(names@).contains(#[trigger] roots@[slot].spec_bytes()) by {
            assert(name_members(roots@).contains(roots@[slot].spec_bytes()));
        }
        assert(edge_names_present(names@, edge_rows@, roots@));
    }
    let indices = index_edges(&names, &edge_rows, roots).unwrap();
    proof { canonical_source_rows(names@, edge_rows@, edges@); }
    Topology { names, edge_rows, indices }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Delta {
    pub kind: String,
    pub path: String,
    pub old_blob: Option<String>,
    pub new_blob: Option<String>,
    pub old_mode: Option<String>,
    pub new_mode: Option<String>,
}

pub fn admit_tree(expected: &str, observed: &str) -> (result: Result<(), &'static str>)
    ensures result == if expected@ == observed@ { Ok(()) } else { Err("fixed endpoint tree mismatch") },
{
    if equal_text(expected, observed) { Ok(()) } else { Err("fixed endpoint tree mismatch") }
}

pub open spec fn delta_text(value: Option<String>) -> Option<Seq<char>> {
    match value { Some(text) => Some(text@), None => None }
}

fn delta_member_matches(expected: &Option<String>, observed: &Option<String>) -> (same: bool)
    ensures same == (delta_text(*expected) == delta_text(*observed)),
{
    match (expected, observed) {
        (None, None) => true,
        (Some(a), Some(b)) => equal_text(a.as_str(), b.as_str()),
        _ => false,
    }
}

impl Delta {
    pub open spec fn evidence(&self) -> (Seq<char>, Seq<char>, Option<Seq<char>>, Option<Seq<char>>, Option<Seq<char>>, Option<Seq<char>>) {
        (self.kind@, self.path@, delta_text(self.old_blob), delta_text(self.new_blob),
            delta_text(self.old_mode), delta_text(self.new_mode))
    }

    fn evidence_matches(&self, observed: &Self) -> (same: bool)
        ensures same == (self.evidence() == observed.evidence()),
    {
        equal_text(self.kind.as_str(), observed.kind.as_str())
            && equal_text(self.path.as_str(), observed.path.as_str())
            && delta_member_matches(&self.old_blob, &observed.old_blob)
            && delta_member_matches(&self.new_blob, &observed.new_blob)
            && delta_member_matches(&self.old_mode, &observed.old_mode)
            && delta_member_matches(&self.new_mode, &observed.new_mode)
    }
}

pub fn admit_delta(expected: &[Delta], observed: &[Delta]) -> (result: Result<(), &'static str>)
    ensures result == if expected@.map_values(|row: Delta| row.evidence())
            == observed@.map_values(|row: Delta| row.evidence()) {
        Ok(())
    } else { Err("DELTA differs from fixed endpoints") },
{
    let ghost expected_rows = expected@.map_values(|row: Delta| row.evidence());
    let ghost observed_rows = observed@.map_values(|row: Delta| row.evidence());
    if expected.len() != observed.len() {
        assert(expected_rows.len() != observed_rows.len());
        assert(expected_rows != observed_rows);
        return Err("DELTA differs from fixed endpoints");
    }
    for i in 0..expected.len()
        invariant expected.len() == observed.len(),
            expected_rows == expected@.map_values(|row: Delta| row.evidence()),
            observed_rows == observed@.map_values(|row: Delta| row.evidence()),
            forall|j: int| 0 <= j < i ==> #[trigger] expected@[j].evidence() == observed@[j].evidence(),
    {
        if !expected[i].evidence_matches(&observed[i]) {
            assert(expected_rows[i as int] != observed_rows[i as int]);
            assert(expected_rows != observed_rows);
            return Err("DELTA differs from fixed endpoints");
        }
    }
    assert(expected_rows =~= observed_rows);
    Ok(())
}

pub fn scheduling_paths(scheduling: bool, delta: &[Delta]) -> (paths: Option<Vec<&str>>)
    ensures match paths {
        None => !scheduling,
        Some(paths) => scheduling && paths.len() == delta.len()
            && paths@.map_values(|path: &str| path@) == delta@.map_values(|row: Delta| row.path@),
    },
{
    if !scheduling {
        return None;
    }
    let mut paths: Vec<&str> = Vec::new();
    for i in 0..delta.len()
        invariant paths.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] paths@[j]@ == delta@[j].path@,
    {
        paths.push(delta[i].path.as_str());
    }
    assert(paths@.map_values(|path: &str| path@) =~= delta@.map_values(|row: Delta| row.path@));
    Some(paths)
}

pub trait SeedEncoder {
    spec fn encoded(&self, reference: Seq<char>, reason: Seq<char>, node: Seq<char>) -> Seq<char>;
    fn encode(&self, fields: [&str; 3]) -> (id: String)
        ensures id@ == self.encoded(fields[0]@, fields[1]@, fields[2]@);
}

pub struct Seed {
    pub id: String,
    pub node: String,
    pub reference: String,
    pub reason: String,
}

impl Seed {
    pub open spec fn key(&self) -> (Seq<u8>, Seq<u8>, Seq<u8>, Seq<u8>) {
        (vstd::utf8::encode_utf8(self.id@), vstd::utf8::encode_utf8(self.node@),
            vstd::utf8::encode_utf8(self.reference@), vstd::utf8::encode_utf8(self.reason@))
    }

    pub open spec fn same(&self, other: &Self) -> bool { self.key() == other.key() }

    pub open spec fn less(&self, other: &Self) -> bool {
        let a = self.key();
        let b = other.key();
        byte_lt(a.0, b.0) || a.0 == b.0 && (
            byte_lt(a.1, b.1) || a.1 == b.1 && (
                byte_lt(a.2, b.2) || a.2 == b.2 && byte_lt(a.3, b.3)))
    }

    pub open spec fn order_spec(&self, other: &Self) -> Ordering {
        if self.same(other) { Ordering::Equal }
        else if self.less(other) { Ordering::Less }
        else { Ordering::Greater }
    }

    pub fn compare(&self, other: &Self) -> (order: Ordering)
        ensures order == self.order_spec(other),
    {
        proof { seed_order_laws(self, other, other); }
        let id = compare_bytes(self.id.as_str().as_bytes(), other.id.as_str().as_bytes());
        if id < 0 { return Ordering::Less; }
        if id > 0 { return Ordering::Greater; }
        let node = compare_bytes(self.node.as_str().as_bytes(), other.node.as_str().as_bytes());
        if node < 0 { return Ordering::Less; }
        if node > 0 { return Ordering::Greater; }
        let reference = compare_bytes(self.reference.as_str().as_bytes(), other.reference.as_str().as_bytes());
        if reference < 0 { return Ordering::Less; }
        if reference > 0 { return Ordering::Greater; }
        let reason = compare_bytes(self.reason.as_str().as_bytes(), other.reason.as_str().as_bytes());
        if reason < 0 { Ordering::Less }
        else if reason > 0 { Ordering::Greater }
        else { Ordering::Equal }
    }
}

proof fn byte_order_facts(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    ensures a == b || byte_lt(a, b) || byte_lt(b, a),
        byte_lt(a, b) ==> a != b && !byte_lt(b, a),
        byte_lt(b, a) ==> b != a,
        byte_lt(a, b) && byte_lt(b, c) ==> byte_lt(a, c),
        byte_lt(a, c) ==> a != c,
{
    byte_trichotomy(a, b);
    byte_lt_asymmetric(a, b);
    if byte_lt(a, b) { byte_lt_strict(a, b); }
    if byte_lt(b, a) { byte_lt_strict(b, a); }
    if byte_lt(a, b) && byte_lt(b, c) { byte_lt_transitive(a, b, c); }
    if byte_lt(a, c) { byte_lt_strict(a, c); }
}

pub proof fn seed_order_laws(a: &Seed, b: &Seed, c: &Seed)
    ensures (a.order_spec(b) == Ordering::Equal) == a.same(b),
        (a.order_spec(b) == Ordering::Less) == (b.order_spec(a) == Ordering::Greater),
        a.order_spec(b) == Ordering::Less && b.order_spec(c) == Ordering::Less
            ==> a.order_spec(c) == Ordering::Less,
{
    byte_order_facts(a.key().0, b.key().0, c.key().0);
    byte_order_facts(a.key().1, b.key().1, c.key().1);
    byte_order_facts(a.key().2, b.key().2, c.key().2);
    byte_order_facts(a.key().3, b.key().3, c.key().3);
}

impl Clone for Seed {
    fn clone(&self) -> (out: Self)
        ensures out == *self,
    {
        Self { id: self.id.clone(), node: self.node.clone(),
            reference: self.reference.clone(), reason: self.reason.clone() }
    }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Seed {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}

impl PartialEq for Seed {
    fn eq(&self, other: &Self) -> (equal: bool)
        ensures equal == self.same(other),
    {
        match self.compare(other) { Ordering::Equal => true, _ => false }
    }
}

impl Eq for Seed {}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::OrdSpecImpl for Seed {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering { self.order_spec(other) }
}

impl Ord for Seed {
    fn cmp(&self, other: &Self) -> (order: Ordering)
        ensures order == self.order_spec(other),
    { self.compare(other) }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Seed {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(self.order_spec(other))
    }
}

impl PartialOrd for Seed {
    fn partial_cmp(&self, other: &Self) -> (order: Option<Ordering>)
        ensures order == Some(self.order_spec(other)),
    { Some(self.compare(other)) }
}

pub proof fn seed_obeys_cmp()
    ensures vstd::laws_cmp::obeys_cmp::<Seed>(),
{
    use vstd::std_specs::cmp::{PartialEqSpec, PartialOrdSpec, OrdSpec};
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    assert forall|a: Seed, b: Seed|
        a.partial_cmp_spec(&b) == Some(Ordering::Less)
            <==> b.partial_cmp_spec(&a) == Some(Ordering::Greater) by {
        seed_order_laws(&a, &b, &b);
    }
    assert forall|a: Seed, b: Seed, c: Seed|
        a.partial_cmp_spec(&b) == Some(Ordering::Less)
            && b.partial_cmp_spec(&c) == Some(Ordering::Less)
            implies a.partial_cmp_spec(&c) == Some(Ordering::Less) by {
        seed_order_laws(&a, &b, &c);
    }
    assert forall|a: Seed, b: Seed, c: Seed|
        a.partial_cmp_spec(&b) == Some(Ordering::Greater)
            && b.partial_cmp_spec(&c) == Some(Ordering::Greater)
            implies a.partial_cmp_spec(&c) == Some(Ordering::Greater) by {
        seed_order_laws(&a, &b, &c);
        seed_order_laws(&b, &c, &a);
        seed_order_laws(&c, &b, &a);
    }
}

#[cfg(verus_keep_ghost)]
pub type SeedFields = (Seq<char>, Seq<char>, Seq<char>, Seq<char>);

pub open spec fn seed_fields(seed: Seed) -> SeedFields {
    (seed.id@, seed.node@, seed.reference@, seed.reason@)
}

pub open spec fn encoded_fields(encoder: &impl SeedEncoder, node: Seq<char>, reference: Seq<char>, reason: Seq<char>) -> SeedFields {
    (encoder.encoded(reference, reason, node), node, reference, reason)
}

pub fn insert_seed(seeds: &mut BTreeSet<Seed>, encoder: &impl SeedEncoder, node: String, reference: String, reason: &str)
    requires vstd::std_specs::btree::btree_set_inv(old(seeds)),
    ensures vstd::std_specs::btree::btree_set_inv(final(seeds)),
           final(seeds)@.map(|s: Seed| seed_fields(s)) == old(seeds)@.map(|s: Seed| seed_fields(s))
        .insert(encoded_fields(encoder, node@, reference@, reason@)),
{
    proof { seed_obeys_cmp(); }
    let id = encoder.encode([reference.as_str(), reason, node.as_str()]);
    let seed = Seed { id, node, reference, reason: reason.to_owned() };
    let ghost before = seeds@;
    proof { before.lemma_set_map_insert_commute(seed, |s: Seed| seed_fields(s)); }
    let inserted = seeds.insert(seed);
    proof {
        if !inserted {
            use vstd::std_specs::cmp::OrdSpec;
            let stored = choose|stored: Seed| before.contains(stored) && seed.cmp_spec(&stored) is Equal;
            assert(seed.same(&stored));
            vstd::utf8::encode_utf8_decode_utf8(seed.id@);
            vstd::utf8::encode_utf8_decode_utf8(stored.id@);
            vstd::utf8::encode_utf8_decode_utf8(seed.node@);
            vstd::utf8::encode_utf8_decode_utf8(stored.node@);
            vstd::utf8::encode_utf8_decode_utf8(seed.reference@);
            vstd::utf8::encode_utf8_decode_utf8(stored.reference@);
            vstd::utf8::encode_utf8_decode_utf8(seed.reason@);
            vstd::utf8::encode_utf8_decode_utf8(stored.reason@);
            assert(seed_fields(stored) == seed_fields(seed));
            before.lemma_map_contains(|s: Seed| seed_fields(s), seed_fields(seed));
        }
    }
}

pub open spec fn delta_fields(encoder: &impl SeedEncoder, d: Delta) -> SeedFields {
    encoded_fields(encoder, "file:"@ + d.path@, d.path@, "delta-path"@)
}

pub fn insert_delta_seeds(seeds: &mut BTreeSet<Seed>, delta: &[Delta], encoder: &impl SeedEncoder)
    requires vstd::std_specs::btree::btree_set_inv(old(seeds)),
    ensures vstd::std_specs::btree::btree_set_inv(final(seeds)),
           final(seeds)@.map(|s: Seed| seed_fields(s)) == old(seeds)@.map(|s: Seed| seed_fields(s))
        + delta@.map_values(|d: Delta| delta_fields(encoder, d)).to_set(),
{
    use vstd::string::StringExecFns;
    let ghost before = seeds@.map(|s: Seed| seed_fields(s));
    let mut at: usize = 0;
    while at < delta.len()
        invariant vstd::std_specs::btree::btree_set_inv(seeds), at <= delta.len(), seeds@.map(|s: Seed| seed_fields(s)) == before
            + delta@.take(at as int).map_values(|d: Delta| delta_fields(encoder, d)).to_set(),
        decreases delta.len() - at,
    {
        let d = &delta[at];
        let node = "file:".to_owned().concat(d.path.as_str());
        insert_seed(seeds, encoder, node, d.path.clone(), "delta-path");
        proof {
            let prefix = delta@.take(at as int);
            assert(delta@.take(at as int + 1) =~= prefix.push(*d));
            let keys = prefix.map_values(|d: Delta| delta_fields(encoder, d));
            assert(prefix.push(*d).map_values(|d: Delta| delta_fields(encoder, d)) =~= keys.push(delta_fields(encoder, *d)));
            keys.lemma_push_to_set_commute(delta_fields(encoder, *d));
        }
        at += 1;
    }
    assert(delta@.take(at as int) =~= delta@);
}

pub trait RecordTargets {
    spec fn targets(&self) -> Seq<String>;
    fn target_rows(&self) -> (rows: Vec<&String>)
        ensures rows@.map_values(|row: &String| *row) == self.targets();
}

pub open spec fn record_seed_fields(encoder: &impl SeedEncoder, reference: Seq<char>, targets: Seq<String>)
    -> Set<SeedFields>
{
    targets.map_values(|target: String| encoded_fields(encoder, target@, reference, "record-change"@)).to_set()
}

fn insert_record_seeds(
    seeds: &mut BTreeSet<Seed>, encoder: &impl SeedEncoder, reference: &str, targets: &impl RecordTargets,
)
    requires vstd::std_specs::btree::btree_set_inv(old(seeds)),
    ensures vstd::std_specs::btree::btree_set_inv(final(seeds)),
           final(seeds)@.map(|seed: Seed| seed_fields(seed)) ==
        old(seeds)@.map(|seed: Seed| seed_fields(seed)) + record_seed_fields(encoder, reference@, targets.targets()),
{
    let ghost before = seeds@.map(|seed: Seed| seed_fields(seed));
    let rows = targets.target_rows();
    let ghost contents = rows@.map_values(|row: &String| *row);
    for i in 0..rows.len()
        invariant vstd::std_specs::btree::btree_set_inv(seeds), contents == rows@.map_values(|row: &String| *row), contents == targets.targets(),
            seeds@.map(|seed: Seed| seed_fields(seed)) ==
                before + record_seed_fields(encoder, reference@, contents.take(i as int)),
    {
        let target = rows[i];
        insert_seed(seeds, encoder, target.clone(), reference.to_owned(), "record-change");
        proof {
            let prefix = contents.take(i as int);
            let key = encoded_fields(encoder, target@, reference@, "record-change"@);
            assert(contents[i as int] == *target);
            assert(contents.take(i as int + 1) =~= prefix.push(*target));
            let fields = prefix.map_values(|node: String| encoded_fields(encoder, node@, reference@, "record-change"@));
            assert(prefix.push(*target).map_values(|node: String| encoded_fields(encoder, node@, reference@, "record-change"@))
                =~= fields.push(key));
            fields.lemma_push_to_set_commute(key);
            assert(seeds@.map(|seed: Seed| seed_fields(seed)) =~=
                before + record_seed_fields(encoder, reference@, contents.take(i as int + 1)));
        }
    }
    assert(contents.take(rows.len() as int) =~= contents);
}

pub open spec fn record_targets<T: RecordTargets>(record: Option<(&str, &T)>) -> Seq<String> {
    match record { Some((_, targets)) => targets.targets(), None => Seq::empty() }
}

pub open spec fn different_record_paths<T>(
    base: Option<(&str, &T)>, candidate: Option<(&str, &T)>,
) -> bool {
    match (base, candidate) { (Some((a, _)), Some((b, _))) => a@ != b@, _ => false }
}

/// A value difference or registry move seeds every consumer at both endpoints.
pub fn register_record_change<T: RecordTargets>(
    fields: &mut Vec<String>, seeds: &mut BTreeSet<Seed>, encoder: &impl SeedEncoder, reference: &str,
    base: Option<(&str, &T)>, candidate: Option<(&str, &T)>,
) -> (changed: bool)
    requires vstd::std_specs::btree::btree_set_inv(old(seeds)),
    ensures vstd::std_specs::btree::btree_set_inv(final(seeds)),
           changed == (old(fields).len() != 0 || different_record_paths(base, candidate)),
        if different_record_paths(base, candidate) {
            final(fields).len() == old(fields).len() + 1 && final(fields)@.drop_last() == old(fields)@
                && final(fields)@.last()@ == "/$registry_path"@
        } else { final(fields)@ == old(fields)@ },
        final(seeds)@.map(|seed: Seed| seed_fields(seed)) == old(seeds)@.map(|seed: Seed| seed_fields(seed))
            + if changed {
                record_seed_fields(encoder, reference@, record_targets(base))
                + record_seed_fields(encoder, reference@, record_targets(candidate))
            } else { Set::empty() },
{
    let changed = register_path_change(fields,
        match base { Some((path, _)) => Some(path), None => None },
        match candidate { Some((path, _)) => Some(path), None => None });
    if changed {
        let ghost before = seeds@.map(|seed: Seed| seed_fields(seed));
        if let Some((_, targets)) = base {
            insert_record_seeds(seeds, encoder, reference, targets);
        }
        assert(seeds@.map(|seed: Seed| seed_fields(seed)) =~=
            before + record_seed_fields(encoder, reference@, record_targets(base)));
        if let Some((_, targets)) = candidate {
            insert_record_seeds(seeds, encoder, reference, targets);
        }
        assert(seeds@.map(|seed: Seed| seed_fields(seed)) =~= before
            + (record_seed_fields(encoder, reference@, record_targets(base))
                + record_seed_fields(encoder, reference@, record_targets(candidate))));
    } else {
        assert(seeds@.map(|seed: Seed| seed_fields(seed)) =~=
            old(seeds)@.map(|seed: Seed| seed_fields(seed)) + Set::empty());
    }
    changed
}

pub fn insert_edge_seeds(seeds: &mut BTreeSet<Seed>, encoder: &impl SeedEncoder, edge: &Edge, reference: &str)
    requires vstd::std_specs::btree::btree_set_inv(old(seeds)),
    ensures vstd::std_specs::btree::btree_set_inv(final(seeds)),
           final(seeds)@.map(|s: Seed| seed_fields(s)) == old(seeds)@.map(|s: Seed| seed_fields(s))
        .insert(encoded_fields(encoder, edge.from@, reference@, "edge-change"@))
        .insert(encoded_fields(encoder, edge.to@, reference@, "edge-change"@)),
{
    insert_seed(seeds, encoder, edge.from.clone(), reference.to_owned(), "edge-change");
    insert_seed(seeds, encoder, edge.to.clone(), reference.to_owned(), "edge-change");
}

/// Preserve the node field and position of every actual Seed, including duplicates.
pub open spec fn seed_node_names(seeds: Seq<Seed>) -> Set<Seq<u8>> {
    indexed_keys(seeds.len() as int, |_i: int| true, |i: int| seeds[i].key().1)
}

pub broadcast proof fn seed_node_names_membership(seeds: Seq<Seed>, key: Seq<u8>)
    ensures (#[trigger] seed_node_names(seeds).contains(key)) <==>
        exists|at: int| 0 <= at < seeds.len()
        && (#[trigger] seeds[at]).key().1 == key,
{
    let selected = |_i: int| true;
    let project = |i: int| seeds[i].key().1;
    indexed_key_matches(seeds.len() as int, selected, project, key);
    assert(seed_node_names(seeds) == indexed_keys(seeds.len() as int, selected, project));
    if indexed_keys(seeds.len() as int, selected, project).contains(key) {
        let at = choose|at: int| 0 <= at < seeds.len() as int && selected(at) && (#[trigger] project(at)) == key;
        assert(0 <= at < seeds.len()
        && (seeds[at]).key().1 == key);
    } else if exists|at: int| 0 <= at < seeds.len()
        && (#[trigger] seeds[at]).key().1 == key {
        let at = choose|at: int| 0 <= at < seeds.len()
        && (#[trigger] seeds[at]).key().1 == key;
        assert(0 <= at < seeds.len() as int && selected(at) && (project(at)) == key);
    }
}

pub fn seed_roots<'a>(seeds: &'a [Seed]) -> (out: Vec<&'a str>)
    ensures out.len() == seeds.len(),
        forall|at: int| 0 <= at < out.len()
            ==> (#[trigger] out@[at]).spec_bytes() == seeds@[at].key().1,
        name_members(out@) == seed_node_names(seeds@),
{
    broadcast use {name_members_membership, seed_node_names_membership};
    let mut out: Vec<&str> = Vec::with_capacity(seeds.len());
    let mut at: usize = 0;
    while at < seeds.len()
        invariant at <= seeds.len(), out.len() == at,
            forall|i: int| 0 <= i < at
                ==> (#[trigger] out@[i]).spec_bytes() == seeds@[i].key().1,
        decreases seeds.len() - at,
    {
        out.push(seeds[at].node.as_str());
        at += 1;
    }
    assert forall|key: Seq<u8>| name_members(out@).contains(key)
        == seed_node_names(seeds@).contains(key) by {
        if name_members(out@).contains(key) {
            let i = choose|i: int| 0 <= i < out.len() && out@[i].spec_bytes() == key;
            assert(seeds@[i].key().1 == key);
        }
        if seed_node_names(seeds@).contains(key) {
            let i = choose|i: int| 0 <= i < seeds.len() && seeds@[i].key().1 == key;
            assert(out@[i].spec_bytes() == key);
        }
    }
    out
}

/// Construct the actual graph directly from Seeds and preserve every root position.
pub fn seed_topology<'a>(edges: &'a [UnionEdge], seeds: &'a [Seed]) -> (out: Topology<'a>)
    ensures canonical_edges(topology_edges(out.edge_rows@)), ordered_names(out.names@),
        name_members(out.names@) == endpoint_names(edges@) + seed_node_names(seeds@),
        out.names.len() == (endpoint_names(edges@) + seed_node_names(seeds@)).len(),
        out.edge_rows.len() == out.names.len(),
        forall|row: int| 0 <= row < out.edge_rows.len()
            ==> source_row_matches(#[trigger] out.edge_rows@[row]@, edges@, out.names@[row].spec_bytes()),
        out.indices.rows.len() == out.names.len(),
        valid_graph(out.indices.rows@),
        forall|row: int| 0 <= row < out.edge_rows.len()
            ==> edge_indices_match(out.names@, out.edge_rows@[row]@, #[trigger] out.indices.rows@[row]@),
        out.indices.roots.len() == seeds.len(),
        forall|at: int| 0 <= at < seeds.len() ==> {
            let index = #[trigger] out.indices.roots@[at];
            index < out.names.len() && out.names@[index as int].spec_bytes() == seeds@[at].key().1
        },
{
    broadcast use {name_members_membership, endpoint_names_membership, seed_node_names_membership};
    let roots = seed_roots(seeds);
    let out = topology(edges, &roots);
    assert forall|at: int| 0 <= at < seeds.len() implies {
        let index = #[trigger] out.indices.roots@[at];
        index < out.names.len() && out.names@[index as int].spec_bytes() == seeds@[at].key().1
    } by {
        assert(roots@[at].spec_bytes() == seeds@[at].key().1);
    }
    out
}

/// One sparse predecessor row. A missing edge denotes a root, not a missing row.
pub struct Predecessor {
    pub node: String,
    pub parent: Option<Edge>,
}

impl Predecessor {
    pub open spec fn name(&self) -> Seq<u8> { vstd::utf8::encode_utf8(self.node@) }
}

impl Clone for Predecessor {
    fn clone(&self) -> (out: Self)
        ensures out == *self,
    {
        let parent = match &self.parent {
            Some(edge) => Some(edge.clone()),
            None => None,
        };
        Self { node: self.node.clone(), parent }
    }
}

pub open spec fn ordered_predecessors(rows: Seq<Predecessor>) -> bool {
    forall|i: int, j: int| 0 <= i < j < rows.len()
        ==> byte_lt((#[trigger] rows[i]).name(), (#[trigger] rows[j]).name())
}

pub open spec fn predecessor_at(rows: Seq<Predecessor>, node: Seq<u8>) -> Option<Predecessor> {
    if exists|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).name() == node {
        Some(rows[choose|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).name() == node])
    } else { None }
}

pub proof fn predecessor_unique(rows: Seq<Predecessor>, node: Seq<u8>, at: int)
    requires ordered_predecessors(rows), 0 <= at < rows.len(), rows[at].name() == node,
    ensures predecessor_at(rows, node) == Some(rows[at]),
{
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).name() == node
        implies i == at by {
        if i < at { byte_lt_strict(rows[i].name(), rows[at].name()); }
        if at < i { byte_lt_strict(rows[at].name(), rows[i].name()); }
    }
}

/// Reverse (target-to-root) edge keys, or failure. The row budget includes the
/// final null/root row, so an accepted chain has fewer edges than stored rows.
#[verifier::opaque]
pub open spec fn predecessor_chain(rows: Seq<Predecessor>, node: Seq<u8>, budget: nat)
    -> Option<Seq<EdgeKey>>
    decreases budget,
{
    if budget == 0 { None }
    else {
        match predecessor_at(rows, node) {
            None => None,
            Some(row) => match row.parent {
                None => Some(Seq::empty()),
                Some(edge) => if edge.to_bytes() != node { None }
                    else { chain_prefix(seq![edge.key()], predecessor_chain(rows, edge.from_bytes(), (budget - 1) as nat)) },
            },
        }
    }
}

pub open spec fn chain_prefix(prefix: Seq<EdgeKey>, tail: Option<Seq<EdgeKey>>) -> Option<Seq<EdgeKey>> {
    match tail { Some(tail) => Some(prefix + tail), None => None }
}

pub open spec fn owned_edge_keys(edges: Seq<Edge>) -> Seq<EdgeKey> {
    edges.map(|i: int, edge: Edge| edge.key())
}

/// An actual continuous root-to-target chain. Each edge is exactly the parent
/// stored at its target row; the first source (or the queried node) is null.
pub open spec fn predecessor_path(rows: Seq<Predecessor>, node: Seq<u8>, path: Seq<EdgeKey>) -> bool {
    (predecessor_at(rows, if path.len() == 0 { node } else { path[0].0 }) matches Some(root)
        && root.parent.is_none())
        && (path.len() > 0 ==> path.last().2 == node)
        && (forall|i: int| 0 <= i < path.len() ==> {
            let key = #[trigger] path[i];
            predecessor_at(rows, key.2) matches Some(row)
                && row.parent matches Some(parent) && parent.key() == key
        })
        && forall|i: int| 0 <= i < path.len() - 1 ==> (#[trigger] path[i]).2 == path[i + 1].0
}

pub proof fn predecessor_chain_valid(rows: Seq<Predecessor>, node: Seq<u8>, budget: nat)
    ensures predecessor_chain(rows, node, budget) matches Some(path) ==> {
        path.len() < budget && predecessor_path(rows, node, path.reverse())
    },
    decreases budget,
{
    // Path validity only needs the observed parent, not the lookup implementation.
    hide(predecessor_at);
    reveal(predecessor_chain);
    if budget > 0 {
        if let Some(row) = predecessor_at(rows, node) {
            if let Some(edge) = row.parent {
                if edge.to_bytes() == node {
                    predecessor_chain_valid(rows, edge.from_bytes(), (budget - 1) as nat);
                    if let Some(tail) = predecessor_chain(rows, edge.from_bytes(), (budget - 1) as nat) {
                        let prefix = tail.reverse();
                        let path = prefix.push(edge.key());
                        assert((seq![edge.key()] + tail).reverse() =~= path);
                        assert forall|i: int| 0 <= i < path.len() implies {
                            let key = #[trigger] path[i];
                            predecessor_at(rows, key.2) matches Some(row)
                                && row.parent matches Some(parent) && parent.key() == key
                        } by {
                            if i == prefix.len() { assert(path[i] == edge.key()); }
                        }
                        assert forall|i: int| 0 <= i < path.len() - 1
                            implies (#[trigger] path[i]).2 == path[i + 1].0 by {
                            if i == prefix.len() - 1 { assert(prefix.last().2 == edge.from_bytes()); }
                        }
                    }
                }
            }
        }
    }
}

proof fn predecessor_path_prefix(rows: Seq<Predecessor>, node: Seq<u8>, path: Seq<EdgeKey>)
    requires predecessor_path(rows, node, path), path.len() > 0,
    ensures predecessor_path(rows, path.last().0, path.drop_last()),
        predecessor_at(rows, node) matches Some(row)
            && row.parent matches Some(parent) && parent.key() == path.last(),
{
    let last = path.last();
    let prefix = path.drop_last();
    assert(predecessor_at(rows, last.2) matches Some(row)
        && row.parent matches Some(parent) && parent.key() == last);
    assert forall|i: int| 0 <= i < prefix.len() implies {
        let key = #[trigger] prefix[i];
        predecessor_at(rows, key.2) matches Some(row)
            && row.parent matches Some(parent) && parent.key() == key
    } by { assert(prefix[i] == path[i]); }
    assert forall|i: int| 0 <= i < prefix.len() - 1
        implies (#[trigger] prefix[i]).2 == prefix[i + 1].0 by { assert(prefix[i] == path[i]); }
    if prefix.len() > 0 { assert(prefix.last().2 == last.0); }
}

pub proof fn predecessor_chain_complete(rows: Seq<Predecessor>, node: Seq<u8>, path: Seq<EdgeKey>, budget: nat)
    requires predecessor_path(rows, node, path), path.len() < budget,
    ensures predecessor_chain(rows, node, budget) == Some(path.reverse()),
    decreases path.len(),
{
    hide(predecessor_at);
    if path.len() > 0 {
        predecessor_path_prefix(rows, node, path);
        let last = path.last();
        let prefix = path.drop_last();
        assert(prefix.len() == path.len() - 1);
        assert(prefix.len() < budget - 1);
        predecessor_chain_complete(rows, last.0, prefix, (budget - 1) as nat);
        let row = predecessor_at(rows, node).unwrap();
        let edge = row.parent.unwrap();
        assert(edge.key() == last);
        assert(last.2 == node);
        reveal(predecessor_chain);
        assert(predecessor_chain(rows, edge.from_bytes(), (budget - 1) as nat) == Some(prefix.reverse()));
        assert(path.reverse() =~= seq![last] + prefix.reverse());
    } else {
        reveal(predecessor_chain);
    }
}

pub open spec fn predecessor_path_nodes(node: Seq<u8>, path: Seq<EdgeKey>) -> Seq<Seq<u8>> {
    Seq::new(path.len() + 1, |i: int| if i == 0 {
        if path.len() == 0 { node } else { path[0].0 }
    } else { path[i - 1].2 })
}

proof fn predecessor_path_edge(rows: Seq<Predecessor>, node: Seq<u8>, path: Seq<EdgeKey>, at: int)
    requires predecessor_path(rows, node, path), 0 <= at < path.len(),
    ensures predecessor_path_nodes(node, path)[at] == path[at].0,
        predecessor_path_nodes(node, path)[at + 1] == path[at].2,
        predecessor_at(rows, predecessor_path_nodes(node, path)[at + 1]) matches Some(row)
            && row.parent matches Some(parent) && parent.key() == path[at],
{
    hide(predecessor_at);
    let nodes = predecessor_path_nodes(node, path);
    assert(nodes.len() == path.len() + 1);
    assert(nodes[at + 1] == path[at].2);
    if at > 0 {
        assert(nodes[at] == path[at - 1].2);
        assert(path[at - 1].2 == path[at].0);
    } else { assert(nodes[at] == path[at].0); }
    assert(predecessor_at(rows, path[at].2) matches Some(row)
        && row.parent matches Some(parent) && parent.key() == path[at]);
}

proof fn predecessor_path_distinct(rows: Seq<Predecessor>, node: Seq<u8>, path: Seq<EdgeKey>, i: int, j: int)
    requires predecessor_path(rows, node, path), 0 <= i < j <= path.len(),
    ensures predecessor_path_nodes(node, path)[i] != predecessor_path_nodes(node, path)[j],
    decreases i,
{
    let nodes = predecessor_path_nodes(node, path);
    if nodes[i] == nodes[j] {
        predecessor_path_edge(rows, node, path, j - 1);
        if i == 0 {
            assert(predecessor_at(rows, nodes[0]) matches Some(row) && row.parent.is_none());
        } else {
            predecessor_path_edge(rows, node, path, i - 1);
            assert(path[i - 1] == path[j - 1]);
            assert(nodes[i - 1] == path[i - 1].0);
            assert(nodes[j - 1] == path[j - 1].0);
            predecessor_path_distinct(rows, node, path, i - 1, j - 1);
        }
    }
}

/// Deterministic parents cannot revisit a node on a path ending at a null row.
/// Thus the finite row budget accepts every valid root chain, regardless of
/// malformed or cyclic rows elsewhere in the same public input.
pub proof fn predecessor_path_bound(rows: Seq<Predecessor>, node: Seq<u8>, path: Seq<EdgeKey>)
    requires predecessor_path(rows, node, path),
    ensures path.len() < rows.len(),
{
    let nodes = predecessor_path_nodes(node, path);
    let names = rows.map(|i: int, row: Predecessor| row.name());
    assert forall|i: int, j: int| 0 <= i < j < nodes.len()
        implies nodes[i] != nodes[j] by { predecessor_path_distinct(rows, node, path, i, j); }
    assert(nodes.no_duplicates());
    nodes.unique_seq_to_set();
    assert(nodes.to_set().subset_of(names.to_set())) by {
        assert forall|name: Seq<u8>| nodes.to_set().contains(name) implies names.to_set().contains(name) by {
            let i = choose|i: int| 0 <= i < nodes.len() && nodes[i] == name;
            if i == 0 {
                assert(predecessor_at(rows, name).is_some());
            } else {
                assert(predecessor_at(rows, path[i - 1].2).is_some());
            }
            let at = choose|at: int| 0 <= at < rows.len() && (#[trigger] rows[at]).name() == name;
            assert(names[at] == name);
        }
    }
    vstd::set_lib::lemma_len_subset(nodes.to_set(), names.to_set());
    names.lemma_cardinality_of_set();
}

pub proof fn predecessor_chain_characterization(rows: Seq<Predecessor>, node: Seq<u8>, budget: nat)
    ensures predecessor_chain(rows, node, budget).is_some() ==
        exists|path: Seq<EdgeKey>| predecessor_path(rows, node, path) && path.len() < budget,
{
    predecessor_chain_valid(rows, node, budget);
    if let Some(path) = predecessor_chain(rows, node, budget) {
        assert(predecessor_path(rows, node, path.reverse()));
    }
    if exists|path: Seq<EdgeKey>| predecessor_path(rows, node, path) && path.len() < budget {
        let path = choose|path: Seq<EdgeKey>| predecessor_path(rows, node, path) && path.len() < budget;
        predecessor_chain_complete(rows, node, path, budget);
    }
}

pub proof fn predecessor_tree_complete(rows: Seq<Predecessor>, node: Seq<u8>)
    ensures predecessor_chain(rows, node, rows.len()).is_some() ==
        exists|path: Seq<EdgeKey>| predecessor_path(rows, node, path),
{
    predecessor_chain_characterization(rows, node, rows.len());
    if exists|path: Seq<EdgeKey>| predecessor_path(rows, node, path) {
        let path = choose|path: Seq<EdgeKey>| predecessor_path(rows, node, path);
        predecessor_path_bound(rows, node, path);
        predecessor_chain_complete(rows, node, path, rows.len());
    }
}

/// Sole owner of sorted predecessor rows. Constructors validate order once;
/// lookup never copies the inventory or allocates temporary string keys.
pub struct PredecessorTree {
    rows: Vec<Predecessor>,
}

impl PredecessorTree {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { ordered_predecessors(self.rows@) }

    pub closed spec fn view(&self) -> Seq<Predecessor> { self.rows@ }

    pub fn entries(&self) -> (out: &[Predecessor])
        ensures out@ == self.view(), ordered_predecessors(out@),
    {
        proof { use_type_invariant(self); }
        &self.rows
    }

    /// Reject unsorted or repeated node names, including equal bytes from
    /// separately allocated strings. Parent validity is checked by witness.
    pub fn new(rows: Vec<Predecessor>) -> (out: Option<Self>)
        ensures out.is_some() == ordered_predecessors(rows@),
            out matches Some(tree) ==> tree.view() == rows@,
    {
        let mut end: usize = 1;
        while end < rows.len()
            invariant 1 <= end, end <= rows.len() || rows.len() == 0,
                forall|i: int, j: int| 0 <= i < j < end && j < rows.len()
                    ==> byte_lt((#[trigger] rows@[i]).name(), (#[trigger] rows@[j]).name()),
            decreases rows.len() - end,
        {
            let order = compare_bytes(rows[end - 1].node.as_str().as_bytes(), rows[end].node.as_str().as_bytes());
            if order != -1 {
                proof {
                    if ordered_predecessors(rows@) {
                        if order == 0 { byte_lt_strict(rows@[end as int - 1].name(), rows@[end as int].name()); }
                        else { byte_lt_asymmetric(rows@[end as int - 1].name(), rows@[end as int].name()); }
                        assert(false);
                    }
                }
                return None;
            }
            proof {
                assert forall|i: int, j: int| 0 <= i < j < end + 1 && j < rows.len()
                    implies byte_lt((#[trigger] rows@[i]).name(), (#[trigger] rows@[j]).name()) by {
                    if j == end && i < end - 1 {
                        byte_lt_transitive(rows@[i].name(), rows@[end as int - 1].name(), rows@[j].name());
                    }
                }
            }
            end += 1;
        }
        Some(Self { rows })
    }

    fn lookup(&self, node: &str) -> (out: Option<&Predecessor>)
        ensures match out {
            Some(row) => predecessor_at(self.view(), node.spec_bytes()) == Some(*row),
            None => predecessor_at(self.view(), node.spec_bytes()).is_none(),
        },
    {
        proof { use_type_invariant(self); }
        let mut low: usize = 0;
        let mut high = self.rows.len();
        while low < high
            invariant ordered_predecessors(self.rows@), 0 <= low <= high <= self.rows.len(),
                forall|i: int| 0 <= i < low ==> byte_lt((#[trigger] self.rows@[i]).name(), node.spec_bytes()),
                forall|i: int| high <= i < self.rows.len() ==> byte_lt(node.spec_bytes(), (#[trigger] self.rows@[i]).name()),
            decreases high - low,
        {
            let mid = low + (high - low) / 2;
            let order = compare_bytes(self.rows[mid].node.as_str().as_bytes(), node.as_bytes());
            if order == 0 {
                proof { predecessor_unique(self.rows@, node.spec_bytes(), mid as int); }
                return Some(&self.rows[mid]);
            } else if order == -1 {
                proof {
                    assert forall|i: int| 0 <= i < mid + 1
                        implies byte_lt((#[trigger] self.rows@[i]).name(), node.spec_bytes()) by {
                        if low <= i < mid {
                            byte_lt_transitive(self.rows@[i].name(), self.rows@[mid as int].name(), node.spec_bytes());
                        }
                    }
                }
                low = mid + 1;
            } else {
                proof {
                    assert forall|i: int| mid <= i < self.rows.len()
                        implies byte_lt(node.spec_bytes(), (#[trigger] self.rows@[i]).name()) by {
                        if mid < i < high {
                            byte_lt_transitive(node.spec_bytes(), self.rows@[mid as int].name(), self.rows@[i].name());
                        }
                    }
                }
                high = mid;
            }
        }
        proof {
            assert forall|i: int| 0 <= i < self.rows.len()
                implies (#[trigger] self.rows@[i]).name() != node.spec_bytes() by {
                if i < low { byte_lt_strict(self.rows@[i].name(), node.spec_bytes()); }
                else { byte_lt_strict(node.spec_bytes(), self.rows@[i].name()); }
            }
        }
        None
    }

    pub fn witness(&self, node: &str) -> (out: Option<Vec<Edge>>)
        ensures
            out.is_some() == predecessor_chain(self.view(), node.spec_bytes(), self.view().len()).is_some(),
            out.is_some() == exists|path: Seq<EdgeKey>| predecessor_path(self.view(), node.spec_bytes(), path),
            out matches Some(path) ==> {
                owned_edge_keys(path@) == predecessor_chain(self.view(), node.spec_bytes(), self.view().len()).unwrap().reverse()
                    && path.len() < self.view().len()
                    && predecessor_path(self.view(), node.spec_bytes(), owned_edge_keys(path@))
            },
    {
        let out = self.witness_chain(node);
        proof {
            predecessor_chain_valid(self.view(), node.spec_bytes(), self.view().len());
            predecessor_tree_complete(self.view(), node.spec_bytes());
        }
        out
    }

    fn witness_chain(&self, node: &str) -> (out: Option<Vec<Edge>>)
        ensures
            out.is_some() == predecessor_chain(self.view(), node.spec_bytes(), self.view().len()).is_some(),
            out matches Some(path) ==> {
                owned_edge_keys(path@) == predecessor_chain(self.view(), node.spec_bytes(), self.view().len()).unwrap().reverse()
                    && path.len() < self.view().len()
            },
    {
        let ghost expected = predecessor_chain(self.view(), node.spec_bytes(), self.view().len());
        let mut current = node;
        let mut path: Vec<&Edge> = Vec::new();
        let mut remaining = self.rows.len();
        while remaining > 0
            invariant remaining <= self.rows.len(), path.len() + remaining == self.rows.len(),
                expected == predecessor_chain(self.view(), node.spec_bytes(), self.view().len()),
                expected == chain_prefix(reference_edge_keys(path@), predecessor_chain(self.view(), current.spec_bytes(), remaining as nat)),
            decreases remaining,
        {
            proof { reveal(predecessor_chain); }
            let row = match self.lookup(current) { Some(row) => row, None => { return None; } };
            match &row.parent {
                None => {
                    proof { assert(expected == Some(reference_edge_keys(path@))); }
                    return Some(materialize_reverse_path(&path));
                },
                Some(edge) => {
                    if compare_bytes(edge.to.as_str().as_bytes(), current.as_bytes()) != 0 { return None; }
                    let ghost before = reference_edge_keys(path@);
                    path.push(edge);
                    current = edge.from.as_str();
                    remaining -= 1;
                    proof {
                        assert(reference_edge_keys(path@) =~= before.push(edge.key()));
                        if let Some(tail) = predecessor_chain(self.view(), current.spec_bytes(), remaining as nat) {
                            assert(before + (seq![edge.key()] + tail) =~= before.push(edge.key()) + tail);
                        }
                    }
                },
            }
        }
        proof { reveal(predecessor_chain); }
        None
    }
}

impl Clone for PredecessorTree {
    fn clone(&self) -> (out: Self)
        ensures out.view() == self.view(),
    {
        proof { use_type_invariant(self); }
        let mut rows: Vec<Predecessor> = Vec::new();
        let mut at = 0;
        while at < self.rows.len()
            invariant at <= self.rows.len(), rows@ == self.rows@.take(at as int),
            decreases self.rows.len() - at,
        {
            rows.push(self.rows[at].clone());
            at += 1;
            assert(rows@ =~= self.rows@.take(at as int));
        }
        Self { rows }
    }
}

fn materialize_reverse_path(edges: &[&Edge]) -> (out: Vec<Edge>)
    ensures out.len() == edges.len(),
        forall|i: int| 0 <= i < out.len() ==> (#[trigger] out@[i]) == *edges@[edges.len() - 1 - i],
        owned_edge_keys(out@) == reference_edge_keys(edges@).reverse(),
{
    let mut out: Vec<Edge> = Vec::new();
    let mut at = edges.len();
    while at > 0
        invariant at <= edges.len(), out.len() + at == edges.len(),
            forall|i: int| 0 <= i < out.len() ==> (#[trigger] out@[i]) == *edges@[edges.len() - 1 - i],
        decreases at,
    {
        at -= 1;
        out.push(edges[at].clone());
    }
    assert(owned_edge_keys(out@) =~= reference_edge_keys(edges@).reverse());
    out
}

#[cfg(verus_keep_ghost)]
pub type PredecessorKey = (Seq<u8>, Option<EdgeKey>);

pub open spec fn parent_key(parent: Option<Edge>) -> Option<EdgeKey> {
    match parent { Some(edge) => Some(edge.key()), None => None }
}

pub open spec fn slot_key(edge_rows: Seq<Vec<&Edge>>, parent: Option<(usize, usize)>) -> Option<EdgeKey> {
    match parent {
        Some((from, slot)) => Some(edge_rows[from as int]@[slot as int].key()),
        None => None,
    }
}

pub open spec fn predecessor_keys(rows: Seq<Predecessor>) -> Seq<PredecessorKey> {
    rows.map(|i: int, row: Predecessor| (row.name(), parent_key(row.parent)))
}

pub open spec fn searched_predecessors(
    names: Seq<&str>, edge_rows: Seq<Vec<&Edge>>, search: Search, end: int,
) -> Set<PredecessorKey> {
    indexed_keys(end, |v: int| v < names.len() && search.distances@[v] < names.len(),
        |v: int| (names[v].spec_bytes(), slot_key(edge_rows, search.parents@[v])))
}

pub broadcast proof fn searched_predecessors_membership(names: Seq<&str>, edge_rows: Seq<Vec<&Edge>>, search: Search, end: int, entry: PredecessorKey)
    ensures (#[trigger] searched_predecessors(names, edge_rows, search, end).contains(entry)) <==>
        exists|v: int| 0 <= v < end && v < names.len()
        && search.distances@[v] < names.len() && entry == (
            (#[trigger] names[v]).spec_bytes(),
            slot_key(edge_rows, search.parents@[v]),
        ),
{
    let selected = |v: int| v < names.len() && search.distances@[v] < names.len();
    let project = |v: int| (names[v].spec_bytes(), slot_key(edge_rows, search.parents@[v]));
    indexed_key_matches(end, selected, project, entry);
    assert(searched_predecessors(names, edge_rows, search, end) == indexed_keys(end, selected, project));
    if indexed_keys(end, selected, project).contains(entry) {
        let v = choose|v: int| 0 <= v < end && selected(v) && (#[trigger] project(v)) == entry;
        assert(0 <= v < end && v < names.len()
        && search.distances@[v] < names.len() && entry == (
            (names[v]).spec_bytes(),
            slot_key(edge_rows, search.parents@[v]),
        ));
    } else if exists|v: int| 0 <= v < end && v < names.len()
        && search.distances@[v] < names.len() && entry == (
            (#[trigger] names[v]).spec_bytes(),
            slot_key(edge_rows, search.parents@[v]),
        ) {
        let v = choose|v: int| 0 <= v < end && v < names.len()
        && search.distances@[v] < names.len() && entry == (
            (#[trigger] names[v]).spec_bytes(),
            slot_key(edge_rows, search.parents@[v]),
        );
        assert(0 <= v < end && selected(v) && (project(v)) == entry);
    }
}

/// Materialize only reached rows in inventory order. Exact typed parent slots
/// come from Search; no new predecessor or sorting decision is introduced.
pub fn predecessors_from_search(names: &[&str], edge_rows: &[Vec<&Edge>], search: &Search)
    -> (out: PredecessorTree)
    requires ordered_names(names@), names.len() == search.distances.len(),
        names.len() == search.parents.len(), edge_rows.len() == names.len(),
        forall|v: int| 0 <= v < names.len() && search.distances@[v] < names.len()
            ==> match #[trigger] search.parents@[v] {
                Some((from, slot)) => from < edge_rows.len() && slot < edge_rows[from as int].len(),
                None => true,
            },
    ensures predecessor_keys(out.view()).to_set() == searched_predecessors(names@, edge_rows@, *search, names.len() as int),
        ordered_predecessors(out.view()),
{
    broadcast use {searched_predecessors_membership};
    let mut rows: Vec<Predecessor> = Vec::new();
    let mut at: usize = 0;
    assert(searched_predecessors(names@, edge_rows@, *search, 0) =~= Set::<PredecessorKey>::empty());
    while at < names.len()
        invariant at <= names.len(), ordered_names(names@), ordered_predecessors(rows@),
            names.len() == search.distances.len(), names.len() == search.parents.len(), edge_rows.len() == names.len(),
            forall|v: int| 0 <= v < names.len() && search.distances@[v] < names.len()
                ==> match #[trigger] search.parents@[v] {
                    Some((from, slot)) => from < edge_rows.len() && slot < edge_rows[from as int].len(),
                    None => true,
                },
            predecessor_keys(rows@).to_set() == searched_predecessors(names@, edge_rows@, *search, at as int),
            forall|i: int, v: int| 0 <= i < rows.len() && at <= v < names.len()
                ==> byte_lt((#[trigger] rows@[i]).name(), (#[trigger] names@[v]).spec_bytes()),
        decreases names.len() - at,
    {
        let ghost before = rows@;
        if search.distances[at] < names.len() {
            let parent = match search.parents[at] {
                Some((from, slot)) => Some(edge_rows[from][slot].clone()),
                None => None,
            };
            rows.push(Predecessor { node: names[at].to_owned(), parent });
            proof {
                let next = (names@[at as int].spec_bytes(), slot_key(edge_rows@, search.parents@[at as int]));
                assert(predecessor_keys(rows@) =~= predecessor_keys(before).push(next));
                predecessor_keys(before).lemma_push_to_set_commute(next);
                assert forall|entry: PredecessorKey| searched_predecessors(names@, edge_rows@, *search, at as int + 1).contains(entry) == (searched_predecessors(names@, edge_rows@, *search, at as int).contains(entry) || entry == next) by {
                    searched_predecessors_membership(names@, edge_rows@, *search, at as int + 1, entry);
                    searched_predecessors_membership(names@, edge_rows@, *search, at as int, entry);
                    if searched_predecessors(names@, edge_rows@, *search, at as int + 1).contains(entry) {
                        let v = choose|v: int| 0 <= v < at as int + 1 && v < names.len()
                            && search.distances@[v] < names.len() && entry == ((#[trigger] names@[v]).spec_bytes(), slot_key(edge_rows@, search.parents@[v]));
                        if v < at { assert(searched_predecessors(names@, edge_rows@, *search, at as int).contains(entry)); }
                    } else if searched_predecessors(names@, edge_rows@, *search, at as int).contains(entry) {
                        let v = choose|v: int| 0 <= v < at as int && v < names.len()
                            && search.distances@[v] < names.len() && entry == ((#[trigger] names@[v]).spec_bytes(), slot_key(edge_rows@, search.parents@[v]));
                        assert(searched_predecessors(names@, edge_rows@, *search, at as int + 1).contains(entry));
                    }
                }
                assert(searched_predecessors(names@, edge_rows@, *search, at as int + 1) =~=
                    searched_predecessors(names@, edge_rows@, *search, at as int).insert(next));
                assert forall|i: int, j: int| 0 <= i < j < rows.len()
                    implies byte_lt((#[trigger] rows@[i]).name(), (#[trigger] rows@[j]).name()) by {
                    if j == before.len() { assert(rows@[j].name() == names@[at as int].spec_bytes()); }
                }
            }
        } else {
            assert forall|entry: PredecessorKey| searched_predecessors(names@, edge_rows@, *search, at as int + 1).contains(entry) == (searched_predecessors(names@, edge_rows@, *search, at as int).contains(entry)) by {
                searched_predecessors_membership(names@, edge_rows@, *search, at as int + 1, entry);
                searched_predecessors_membership(names@, edge_rows@, *search, at as int, entry);
                if searched_predecessors(names@, edge_rows@, *search, at as int + 1).contains(entry) {
                    let v = choose|v: int| 0 <= v < at as int + 1 && v < names.len()
                        && search.distances@[v] < names.len() && entry == ((#[trigger] names@[v]).spec_bytes(), slot_key(edge_rows@, search.parents@[v]));
                    if v < at { assert(searched_predecessors(names@, edge_rows@, *search, at as int).contains(entry)); }
                } else if searched_predecessors(names@, edge_rows@, *search, at as int).contains(entry) {
                    let v = choose|v: int| 0 <= v < at as int && v < names.len()
                        && search.distances@[v] < names.len() && entry == ((#[trigger] names@[v]).spec_bytes(), slot_key(edge_rows@, search.parents@[v]));
                    assert(searched_predecessors(names@, edge_rows@, *search, at as int + 1).contains(entry));
                }
            }
            assert(searched_predecessors(names@, edge_rows@, *search, at as int + 1) =~=
                searched_predecessors(names@, edge_rows@, *search, at as int));
        }
        at += 1;
    }
    PredecessorTree::new(rows).unwrap()
}

pub open spec fn cause_name(name: String) -> Seq<u8> {
    vstd::utf8::encode_utf8(name@)
}

#[verifier::opaque]
pub open spec fn cause_keys(names: Seq<String>) -> Seq<Seq<u8>> {
    names.map_values(|name: String| cause_name(name))
}

#[verifier::opaque]
pub open spec fn ordered_causes(names: Seq<String>) -> bool {
    forall|i: int, j: int| 0 <= i < j < names.len()
        ==> byte_lt(cause_name(#[trigger] names[i]), cause_name(#[trigger] names[j]))
}

/// 节点／边的实际原因状态，按完整起点 ID 字节排序。
pub struct CauseSet {
    names: Vec<String>,
}

impl CauseSet {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool { ordered_causes(self.names@) }

    pub closed spec fn view(&self) -> Seq<String> { self.names@ }

    pub open spec fn keys(&self) -> Seq<Seq<u8>> { cause_keys(self.view()) }

    pub fn from_names(names: &[String]) -> (out: Self)
        ensures out.keys().to_set() == cause_keys(names@).to_set(),
    {
        proof { reveal(cause_keys); }
        let mut out = Self::default();
        let mut at: usize = 0;
        while at < names.len()
            invariant at <= names.len(),
                out.keys().to_set() == cause_keys(names@.take(at as int)).to_set(),
            decreases names.len() - at,
        {
            out.insert(names[at].as_str());
            proof {
                reveal(cause_keys);
                let prefix = cause_keys(names@.take(at as int));
                let key = cause_name(names@[at as int]);
                assert(cause_keys(names@.take(at as int + 1)) =~= prefix.push(key));
                prefix.lemma_push_to_set_commute(key);
            }
            at += 1;
        }
        assert(names@.take(at as int) =~= names@);
        out
    }

    pub fn entries(&self) -> (out: &[String])
        ensures out@ == self.view(), ordered_causes(out@),
    {
        proof { use_type_invariant(self); }
        &self.names
    }

    pub fn into_names(self) -> (out: Vec<String>)
        ensures out@ == self.view(), ordered_causes(out@),
    {
        proof { use_type_invariant(&self); }
        self.names
    }

    pub fn len(&self) -> (out: usize)
        ensures out == self.keys().len(),
    { proof { reveal(cause_keys); } self.names.len() }

    pub fn first(&self) -> (out: Option<&String>)
        ensures out.is_none() == (self.keys().len() == 0),
            out matches Some(name) ==> cause_name(*name) == self.keys()[0],
    {
        proof { reveal(cause_keys); }
        if self.names.len() == 0 { None } else { Some(&self.names[0]) }
    }

    fn locate(&self, name: &str) -> (out: Result<usize, usize>)
        ensures match out {
            Ok(at) => at < self.keys().len() && self.keys()[at as int] == name.spec_bytes(),
            Err(at) => at <= self.keys().len()
                && (forall|i: int| 0 <= i < at ==> byte_lt(#[trigger] self.keys()[i], name.spec_bytes()))
                && (forall|i: int| at <= i < self.keys().len() ==> byte_lt(name.spec_bytes(), #[trigger] self.keys()[i])),
        },
    {
        proof { use_type_invariant(self); reveal(cause_keys); reveal(ordered_causes); }
        let mut low: usize = 0;
        let mut high = self.names.len();
        while low < high
            invariant ordered_causes(self.names@), 0 <= low <= high <= self.names.len(),
                forall|i: int| 0 <= i < low ==> byte_lt(cause_name(#[trigger] self.names@[i]), name.spec_bytes()),
                forall|i: int| high <= i < self.names.len() ==> byte_lt(name.spec_bytes(), cause_name(#[trigger] self.names@[i])),
            decreases high - low,
        {
            proof { reveal(cause_keys); reveal(ordered_causes); }
            let mid = low + (high - low) / 2;
            let order = compare_bytes(self.names[mid].as_str().as_bytes(), name.as_bytes());
            if order == 0 { return Ok(mid); }
            else if order == -1 {
                proof {
                    assert forall|i: int| 0 <= i < mid + 1
                        implies byte_lt(cause_name(#[trigger] self.names@[i]), name.spec_bytes()) by {
                        if low <= i < mid {
                            byte_lt_transitive(cause_name(self.names@[i]), cause_name(self.names@[mid as int]), name.spec_bytes());
                        }
                    }
                }
                low = mid + 1;
            } else {
                proof {
                    assert forall|i: int| mid <= i < self.names.len()
                        implies byte_lt(name.spec_bytes(), cause_name(#[trigger] self.names@[i])) by {
                        if mid < i < high {
                            byte_lt_transitive(name.spec_bytes(), cause_name(self.names@[mid as int]), cause_name(self.names@[i]));
                        }
                    }
                }
                high = mid;
            }
        }
        proof { reveal(cause_keys); }
        Err(low)
    }

    pub fn contains(&self, name: &str) -> (out: bool)
        ensures out == self.keys().to_set().contains(name.spec_bytes()),
    {
        proof { reveal(cause_keys); }
        match self.locate(name) {
            Ok(at) => { assert(self.keys()[at as int] == name.spec_bytes()); true },
            Err(at) => {
                proof {
                    assert forall|i: int| 0 <= i < self.keys().len()
                        implies (#[trigger] self.keys()[i]) != name.spec_bytes() by {
                        if i < at { byte_lt_strict(self.keys()[i], name.spec_bytes()); }
                        else { byte_lt_strict(name.spec_bytes(), self.keys()[i]); }
                    }
                }
                false
            },
        }
    }

    pub fn insert(&mut self, name: &str) -> (added: bool)
        ensures final(self).keys().to_set() == old(self).keys().to_set().insert(name.spec_bytes()),
            added == !old(self).keys().to_set().contains(name.spec_bytes()),
            final(self).keys().len() == old(self).keys().len() + if added { 1int } else { 0int },
            !added ==> final(self).view() == old(self).view(),
    {
        proof { use_type_invariant(&*self); reveal(cause_keys); reveal(ordered_causes); }
        let ghost before = self.names@;
        assert(ordered_causes(before));
        match self.locate(name) {
            Ok(at) => {
                assert(cause_keys(before)[at as int] == name.spec_bytes());
                false
            },
            Err(at) => {
                proof {
                    assert(forall|i: int| 0 <= i < at ==> byte_lt(#[trigger] cause_keys(before)[i], name.spec_bytes()));
                    assert(forall|i: int| at <= i < before.len() ==> byte_lt(name.spec_bytes(), #[trigger] cause_keys(before)[i]));
                    assert forall|i: int| 0 <= i < before.len()
                        implies (#[trigger] cause_keys(before)[i]) != name.spec_bytes() by {
                        if i < at { byte_lt_strict(cause_keys(before)[i], name.spec_bytes()); }
                        else { byte_lt_strict(name.spec_bytes(), cause_keys(before)[i]); }
                    }
                }
                let owned = name.to_owned();
                let mut names = Vec::new();
                std::mem::swap(&mut self.names, &mut names);
                names.insert(at, owned);
                proof {
                    assert(cause_keys(names@) =~= cause_keys(before).insert(at as int, name.spec_bytes()));
                    assert forall|i: int, j: int| 0 <= i < j < names.len()
                        implies byte_lt(cause_name(#[trigger] names@[i]), cause_name(#[trigger] names@[j])) by {
                        if i == at {
                            assert(cause_name(names@[j]) == cause_keys(before)[j - 1]);
                        } else if j == at {
                            assert(cause_name(names@[i]) == cause_keys(before)[i]);
                        } else {
                            let old_i = if i < at { i } else { i - 1 };
                            let old_j = if j < at { j } else { j - 1 };
                            assert(cause_name(names@[i]) == cause_name(before[old_i]));
                            assert(cause_name(names@[j]) == cause_name(before[old_j]));
                        }
                    }
                    assert(cause_keys(names@).to_set() =~= cause_keys(before).to_set().insert(name.spec_bytes())) by {
                        assert forall|key: Seq<u8>| cause_keys(names@).to_set().contains(key)
                            == cause_keys(before).to_set().insert(name.spec_bytes()).contains(key) by {
                            if cause_keys(names@).to_set().contains(key) {
                                let i = choose|i: int| 0 <= i < names.len() && cause_keys(names@)[i] == key;
                                if i != at {
                                    let old_i = if i < at { i } else { i - 1 };
                                    assert(cause_keys(before)[old_i] == key);
                                }
                            }
                            if cause_keys(before).to_set().contains(key) {
                                let i = choose|i: int| 0 <= i < before.len() && cause_keys(before)[i] == key;
                                let next_i = if i < at { i } else { i + 1 };
                                assert(cause_keys(names@)[next_i] == key);
                            }
                            if key == name.spec_bytes() { assert(cause_keys(names@)[at as int] == key); }
                        }
                    }
                }
                self.names = names;
                true
            },
        }
    }
}

impl Default for CauseSet {
    fn default() -> (out: Self)
        ensures out.keys().len() == 0,
    { proof { reveal(cause_keys); reveal(ordered_causes); } Self { names: Vec::new() } }
}

impl Clone for CauseSet {
    fn clone(&self) -> (out: Self)
        ensures out.keys() == self.keys(),
    {
        proof { use_type_invariant(self); reveal(cause_keys); reveal(ordered_causes); }
        let mut names: Vec<String> = Vec::with_capacity(self.names.len());
        let mut at: usize = 0;
        while at < self.names.len()
            invariant at <= self.names.len(), names.len() == at,
                cause_keys(names@) == self.keys().take(at as int), ordered_causes(self.names@),
            decreases self.names.len() - at,
        {
            proof { reveal(cause_keys); reveal(ordered_causes); }
            names.push(self.names[at].as_str().to_owned());
            at += 1;
            assert(cause_keys(names@) =~= self.keys().take(at as int));
        }
        proof { reveal(cause_keys); reveal(ordered_causes); }
        assert(self.keys().len() == self.names.len());
        assert(self.keys().take(at as int) =~= self.keys());
        assert(cause_keys(names@) == self.keys());
        assert forall|i: int, j: int| 0 <= i < j < names.len()
            implies byte_lt(cause_name(#[trigger] names@[i]), cause_name(#[trigger] names@[j])) by {
            reveal(cause_keys);
            reveal(ordered_causes);
            assert(cause_name(names@[i]) == self.keys()[i]);
            assert(cause_name(names@[j]) == self.keys()[j]);
        }
        Self { names }
    }
}

/// 完整的有类型边身份；重复槽位只贡献同一个 map 键。
pub open spec fn outgoing_members(edges: Seq<&Edge>) -> Set<Edge> {
    edges.map_values(|edge: &Edge| *edge).to_set()
}

pub open spec fn edge_causes(rows: Map<Edge, CauseSet>, edge: Edge) -> Set<Seq<u8>> {
    if rows.contains_key(edge) { rows[edge].keys().to_set() } else { Set::empty() }
}

#[cfg(verus_keep_ghost)]
impl vstd::view::DeepView for Edge {
    type V = EdgeKey;
    open spec fn deep_view(&self) -> EdgeKey { self.key() }
}

#[cfg(verus_keep_ghost)]
impl vstd::view::DeepView for CauseSet {
    type V = Seq<String>;
    open spec fn deep_view(&self) -> Seq<String> { self.view() }
}

pub open spec fn canonical_edges(edges: Set<Edge>) -> bool {
    forall|left: Edge, right: Edge| edges.contains(left) && edges.contains(right)
        && (#[trigger] left.key()) == (#[trigger] right.key()) ==> left == right
}

pub open spec fn edge_key_causes(rows: Map<EdgeKey, Seq<String>>, key: EdgeKey) -> Set<Seq<u8>> {
    if rows.contains_key(key) { cause_keys(rows[key]).to_set() } else { Set::empty() }
}

proof fn edge_key_comparison()
    ensures vstd::laws_cmp::obeys_cmp::<Edge>(), vstd::laws_cmp::obeys_cmp_deep_eq::<Edge>(),
{
    use vstd::std_specs::cmp::OrdSpec;
    edge_obeys_cmp();
    assert forall|left: Edge, right: Edge| left.cmp_spec(&right) is Equal
        <==> left.deep_view() == right.deep_view() by {
        match left.kind {
            EdgeKind::Compile => {}, EdgeKind::BuildInput => {}, EdgeKind::RuntimeInput => {},
            EdgeKind::TestExecution => {}, EdgeKind::JudgeTrigger => {},
        }
    }
}

fn merge_edge_cause(rows: &mut BTreeMap<Edge, CauseSet>, edge: &Edge, cause: &str)
    requires vstd::std_specs::btree::btree_map_inv(old(rows)),
    ensures vstd::std_specs::btree::btree_map_inv(final(rows)),
        final(rows)@.contains_key(*edge),
        final(rows)@[ *edge ].keys().to_set() == edge_key_causes(old(rows).deep_view(), edge.key()).insert(cause.spec_bytes()),
        final(rows).deep_view() == old(rows).deep_view().insert(edge.key(), final(rows)@[ *edge ].view()),
        final(rows)@.dom().subset_of(old(rows)@.dom().insert(*edge)),
        (forall|prior: Edge| old(rows)@.contains_key(prior) && (#[trigger] prior.key()) == edge.key()
            ==> prior == *edge) ==> final(rows)@ == old(rows)@.insert(*edge, final(rows)@[ *edge ]),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::cmp::OrdSpec;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { edge_key_comparison(); }
    let ghost old_map = rows@;
    let ghost old_keys = rows.deep_view();
    let removed = rows.remove(edge);
    let ghost remaining = rows@;
    let mut causes = match removed {
        Some(causes) => causes,
        None => CauseSet::default(),
    };
    assert(causes.keys().to_set() == edge_key_causes(old_keys, edge.key()));
    causes.insert(cause);
    let replace = rows.insert(edge.clone(), causes);
    proof {
        if replace is Some {
            let other = choose|k: Edge| remaining.contains_key(k) && edge.cmp_spec(&k) is Equal;
            assert(other.key() == edge.key());
        }
        assert(replace is None);
        assert(rows@ == remaining.insert(*edge, causes));
        if removed is Some {
            let stored = choose|k: Edge| old_map.contains_key(k) && edge.cmp_spec(&k) is Equal
                && old_map[k] == removed.unwrap() && remaining == old_map.remove(k);
            assert(stored.key() == edge.key());
            if stored == *edge { assert(rows@ =~= old_map.insert(*edge, causes)); }
        }
    }
}

/// 真实遍历状态更新：只为提供的完整边键增加本次起点 ID。

proof fn canonical_lookup(map: &BTreeMap<Edge, CauseSet>, eligible: Set<Edge>, edge: Edge)
    requires vstd::std_specs::btree::btree_map_inv(map), canonical_edges(eligible),
        map@.dom().subset_of(eligible), eligible.contains(edge),
    ensures map.deep_view().contains_key(edge.key()) == map@.contains_key(edge),
        edge_key_causes(map.deep_view(), edge.key()) == edge_causes(map@, edge),
        map@.contains_key(edge) ==> map.deep_view()[edge.key()] == map@[edge].view(),
{
    edge_key_comparison();
    reveal(vstd::std_specs::btree::btree_map_deep_view_impl);
    let project = |k: Edge| k.deep_view();
    map@.dom().lemma_map_contains(project, edge.key());
    assert(map.deep_view().dom() == map@.dom().map(project));
    if map@.contains_key(edge) { assert(project(edge) == edge.key()); }
    if map.deep_view().contains_key(edge.key()) {
        let k = choose|k: Edge| map@.contains_key(k) && (#[trigger] k.deep_view()) == edge.key();
        assert(eligible.contains(k));
        assert(k == edge);
    }
}

pub open spec fn edge_keys(edges: Set<Edge>) -> Set<EdgeKey> {
    edges.map(|e: Edge| e.key())
}

proof fn outgoing_projection(row: Seq<&Edge>)
    ensures edge_keys(outgoing_members(row)) == reference_edge_keys(row).to_set(),
{
    let edges = row.map_values(|e: &Edge| *e);
    edges.lemma_to_set_map_commutes(|e: Edge| e.key());
    assert(edges.map_values(|e: Edge| e.key()) =~= reference_edge_keys(row));
}

proof fn canonical_members(edges: Set<Edge>, eligible: Set<Edge>, edge: Edge)
    requires canonical_edges(eligible), edges.subset_of(eligible), eligible.contains(edge),
    ensures edge_keys(edges).contains(edge.key()) == edges.contains(edge),
{
    let project = |e: Edge| e.key();
    edges.lemma_map_contains(project, edge.key());
    if edge_keys(edges).contains(edge.key()) {
        let e = choose|e: Edge| edges.contains(e) && edge.key() == project(e);
        assert(eligible.contains(e));
        assert(e == edge);
    } else if edges.contains(edge) { assert(project(edge) == edge.key()); }
}

proof fn lift_canonical_merge(initial: &BTreeMap<Edge, CauseSet>, result: &BTreeMap<Edge, CauseSet>,
    added: Set<Edge>, cause: &str)
    requires vstd::std_specs::btree::btree_map_inv(initial), vstd::std_specs::btree::btree_map_inv(result),
        canonical_edges(initial@.dom() + added),
        result@.dom().subset_of(initial@.dom() + added),
        result.deep_view().dom() == initial.deep_view().dom() + edge_keys(added),
        forall|key: EdgeKey| #[trigger] edge_key_causes(result.deep_view(), key)
            == edge_key_causes(initial.deep_view(), key) + if edge_keys(added).contains(key)
                { set![cause.spec_bytes()] } else { Set::empty() },
        forall|key: EdgeKey| initial.deep_view().contains_key(key) && !edge_keys(added).contains(key)
            ==> result.deep_view()[key] == initial.deep_view()[key],
    ensures result@.dom() == initial@.dom() + added,
        forall|e: Edge| #[trigger] edge_causes(result@, e) == edge_causes(initial@, e)
            + if added.contains(e) { set![cause.spec_bytes()] } else { Set::empty() },
        forall|e: Edge| initial@.contains_key(e) && !added.contains(e)
            ==> result@[e].view() == initial@[e].view(),
{
    let eligible = initial@.dom() + added;
    assert forall|e: Edge| #[trigger] eligible.contains(e) implies {
        &&& result@.contains_key(e)
        &&& edge_causes(result@, e) == edge_causes(initial@, e)
            + if added.contains(e) { set![cause.spec_bytes()] } else { Set::empty() }
        &&& initial@.contains_key(e) && !added.contains(e)
            ==> result@[e].view() == initial@[e].view()
    } by {
        canonical_lookup(initial, eligible, e);
        canonical_lookup(result, eligible, e);
        canonical_members(added, eligible, e);
    }
    assert(result@.dom() =~= eligible);
    assert forall|e: Edge| edge_causes(result@, e) == edge_causes(initial@, e)
        + if added.contains(e) { set![cause.spec_bytes()] } else { Set::empty() } by {
        if !eligible.contains(e) { assert(!initial@.contains_key(e) && !result@.contains_key(e)); }
    }
    assert forall|e: Edge| initial@.contains_key(e) && !added.contains(e)
        implies result@[e].view() == initial@[e].view() by { assert(eligible.contains(e)); }

}

pub fn merge_traversed_causes(
    rows: &mut BTreeMap<Edge, CauseSet>, outgoing: &[&Edge], cause: &str,
)
    requires vstd::std_specs::btree::btree_map_inv(old(rows)),
    ensures outgoing.len() == 0 ==> final(rows)@ == old(rows)@,
        vstd::std_specs::btree::btree_map_inv(final(rows)),
        final(rows).deep_view().dom() == old(rows).deep_view().dom() + reference_edge_keys(outgoing@).to_set(),
        forall|key: EdgeKey| #[trigger] edge_key_causes(final(rows).deep_view(), key)
            == edge_key_causes(old(rows).deep_view(), key) + if reference_edge_keys(outgoing@).to_set().contains(key) {
                set![cause.spec_bytes()] } else { Set::empty() },
        forall|key: EdgeKey| old(rows).deep_view().contains_key(key) && !reference_edge_keys(outgoing@).to_set().contains(key)
            ==> final(rows).deep_view()[key] == old(rows).deep_view()[key],
        final(rows)@.dom().subset_of(old(rows)@.dom() + outgoing_members(outgoing@)),
        canonical_edges(old(rows)@.dom() + outgoing_members(outgoing@)) ==> {
            &&& final(rows)@.dom() == old(rows)@.dom() + outgoing_members(outgoing@)
            &&& forall|edge: Edge| #[trigger] edge_causes(final(rows)@, edge)
            == edge_causes(old(rows)@, edge) + if outgoing_members(outgoing@).contains(edge) {
                Set::empty().insert(cause.spec_bytes())
            } else { Set::empty() }
            &&& forall|edge: Edge| old(rows)@.contains_key(edge)
            && !outgoing_members(outgoing@).contains(edge)
            ==> final(rows)@[edge].view() == old(rows)@[edge].view()
        },
{
    if outgoing.is_empty() {
        proof { assert(outgoing_members(outgoing@) =~= Set::<Edge>::empty());
            assert(reference_edge_keys(outgoing@).to_set() =~= Set::<EdgeKey>::empty()); }
        return;
    }
    proof { edge_key_comparison(); }
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let ghost before = rows@;
    let ghost initial = *rows;
    let ghost initial_keys = rows.deep_view();
    let ghost eligible = before.dom() + outgoing_members(outgoing@);
    let mut at: usize = 0;
    while at < outgoing.len()
        invariant at <= outgoing.len(), vstd::std_specs::btree::btree_map_inv(rows),
            rows@.dom().subset_of(eligible), outgoing_members(outgoing@).subset_of(eligible),
            rows.deep_view().dom() == initial_keys.dom() + reference_edge_keys(outgoing@.take(at as int)).to_set(),
            forall|key: EdgeKey| #[trigger] edge_key_causes(rows.deep_view(), key) == edge_key_causes(initial_keys, key)
                + if reference_edge_keys(outgoing@.take(at as int)).to_set().contains(key) { set![cause.spec_bytes()] } else { Set::empty() },
            forall|key: EdgeKey| initial_keys.contains_key(key) && !reference_edge_keys(outgoing@.take(at as int)).to_set().contains(key)
                ==> rows.deep_view()[key] == initial_keys[key],
        decreases outgoing.len() - at,
    {
        let edge = outgoing[at];
        let ghost previous = rows@;
        let ghost previous_keys = rows.deep_view();
        proof {
            assert(outgoing_members(outgoing@).contains(*edge)) by {
                assert(outgoing@.map_values(|e: &Edge| *e)[at as int] == *edge);
            }
        }
        merge_edge_cause(rows, edge, cause);
        proof {
            let prefix = outgoing@.take(at as int);
            let keys = reference_edge_keys(prefix);
            assert(reference_edge_keys(outgoing@.take(at as int + 1)) =~= keys.push(edge.key()));
            keys.lemma_push_to_set_commute(edge.key());
            assert forall|key: EdgeKey| edge_key_causes(rows.deep_view(), key) == edge_key_causes(initial_keys, key)
                + if keys.push(edge.key()).to_set().contains(key) { set![cause.spec_bytes()] } else { Set::empty() } by {
                assert(edge_key_causes(previous_keys, key) == edge_key_causes(initial_keys, key)
                    + if keys.to_set().contains(key) { set![cause.spec_bytes()] } else { Set::empty() });
                if key == edge.key() {
                    assert(edge_key_causes(rows.deep_view(), key) == edge_key_causes(previous_keys, key).insert(cause.spec_bytes()));
                    assert(edge_key_causes(previous_keys, key).insert(cause.spec_bytes()) =~=
                        edge_key_causes(initial_keys, key) + set![cause.spec_bytes()]);
                } else {
                    assert(edge_key_causes(rows.deep_view(), key) == edge_key_causes(previous_keys, key));
                }
            }
        }
        at += 1;
    }
    assert(outgoing@.take(at as int) =~= outgoing@);
    proof {
        outgoing_projection(outgoing@);
        if canonical_edges(eligible) { lift_canonical_merge(&initial, rows, outgoing_members(outgoing@), cause); }
    }
}

/// 实际遍历记录；编码和诊断继续使用原外部派生接口。
#[cfg_attr(not(verus_keep_ghost), derive(Debug, serde::Serialize, serde::Deserialize))]
pub struct TraversedEdge {
    pub edge: Edge,
    pub seeds: CauseSet,
}

impl Clone for TraversedEdge {
    fn clone(&self) -> (out: Self)
        ensures out.edge.key() == self.edge.key(), out.seeds.keys() == self.seeds.keys(),
    {
        Self { edge: self.edge.clone(), seeds: self.seeds.clone() }
    }
}

/// Original traversal edges that justify this particular test or judge.
#[verifier::opaque]
pub open spec fn matching_edges(rows: Seq<TraversedEdge>, kind: EdgeKind, target: Seq<u8>) -> Seq<Edge>
    decreases rows.len(),
{
    if rows.len() == 0 { seq![] } else {
        let previous = matching_edges(rows.drop_last(), kind, target);
        let edge = rows.last().edge;
        if edge.kind == kind && edge.to_bytes() == target { previous.push(edge) } else { previous }
    }
}

pub fn target_edges(rows: &[TraversedEdge], kind: EdgeKind, target: &str) -> (edges: Vec<Edge>)
    ensures edges@ == matching_edges(rows@, kind, target.spec_bytes()),
{
    let mut edges = Vec::new();
    let mut at = 0;
    proof { reveal(matching_edges); }
    while at < rows.len()
        invariant at <= rows.len(),
            edges@ == matching_edges(rows@.take(at as int), kind, target.spec_bytes()),
        decreases rows.len() - at,
    {
        let edge = &rows[at].edge;
        if edge.kind == kind && compare_bytes(edge.to.as_str().as_bytes(), target.as_bytes()) == 0 {
            edges.push(edge.clone());
        }
        proof {
            let next = rows@.take(at as int + 1);
            assert(next.last() == rows@[at as int]);
            assert(next.drop_last() =~= rows@.take(at as int));
            reveal(matching_edges);
        }
        at += 1;
    }
    assert(rows@.take(at as int) =~= rows@);
    edges
}

#[verifier::opaque]
pub open spec fn selected_target_keys(rows: Seq<TraversedEdge>) -> Set<Seq<u8>>
    decreases rows.len(),
{
    if rows.len() == 0 { Set::empty() }
    else {
        let prior = selected_target_keys(rows.drop_last());
        let edge = rows.last().edge;
        if edge.kind == EdgeKind::TestExecution { prior.insert(edge.to_bytes()) }
        else { prior }
    }
}

/// 只由真实 test-execution 边选中目标，忽略其他类型和原因集合。
pub fn selected_test_targets(rows: &[TraversedEdge]) -> (out: Vec<String>)
    ensures ordered_causes(out@), cause_keys(out@).to_set() == selected_target_keys(rows@),
{
    proof { reveal(selected_target_keys); }
    let mut targets = CauseSet::default();
    let mut at: usize = 0;
    while at < rows.len()
        invariant at <= rows.len(),
            targets.keys().to_set() == selected_target_keys(rows@.take(at as int)),
        decreases rows.len() - at,
    {
        let edge = &rows[at].edge;
        if let EdgeKind::TestExecution = edge.kind {
            targets.insert(edge.to.as_str());
        }
        proof {
            reveal(selected_target_keys);
            let prefix = rows@.take(at as int + 1);
            assert(prefix.drop_last() =~= rows@.take(at as int));
            assert(prefix.last() == rows@[at as int]);
        }
        at += 1;
    }
    assert(rows@.take(at as int) =~= rows@);
    targets.into_names()
}

/// The host registry determines whether a reached test exists at the candidate endpoint.
pub trait CandidateTestLookup {
    spec fn present(&self, name: Seq<char>) -> bool;
    fn is_test(&self, node: &str) -> (out: bool)
        ensures out == self.present(node@);
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, serde::Serialize, serde::Deserialize))]
pub struct RequiredTest {
    pub node: String,
    pub candidate_present: bool,
    pub execution_edges: Vec<Edge>,
}

pub struct TestReport {
    pub required: Vec<RequiredTest>,
    pub current: Vec<String>,
    pub retired: Vec<String>,
}

pub open spec fn requested_names(rows: Seq<RequiredTest>, present: bool) -> Seq<String> {
    rows.filter(|row: RequiredTest| row.candidate_present == present).map_values(|row: RequiredTest| row.node)
}

/// Select unique test-execution targets once, partition by endpoint, and attach the exact original edges.
pub fn report_tests(rows: &[TraversedEdge], lookup: &impl CandidateTestLookup) -> (out: TestReport)
    ensures
        ordered_causes(out.required@.map_values(|r: RequiredTest| r.node)),
        cause_keys(out.required@.map_values(|r: RequiredTest| r.node)).to_set() == selected_target_keys(rows@),
        out.current@ == requested_names(out.required@, true),
        out.retired@ == requested_names(out.required@, false),
        forall|i: int| 0 <= i < out.required.len() ==> {
            let r = #[trigger] out.required@[i];
            r.candidate_present == lookup.present(r.node@) &&
                r.execution_edges@ == matching_edges(rows@, EdgeKind::TestExecution, cause_name(r.node))
        },
{
    let targets = selected_test_targets(rows);
    let mut required = Vec::new();
    let mut current = Vec::new();
    let mut retired = Vec::new();
    let mut at: usize = 0;
    while at < targets.len()
        invariant at <= targets.len(), required.len() == at,
            required@.map_values(|r: RequiredTest| r.node) == targets@.take(at as int),
            current@ == requested_names(required@, true), retired@ == requested_names(required@, false),
            forall|i: int| 0 <= i < at ==> {
                let r = #[trigger] required@[i];
                r.candidate_present == lookup.present(r.node@) &&
                    r.execution_edges@ == matching_edges(rows@, EdgeKind::TestExecution, cause_name(r.node))
            },
        decreases targets.len() - at,
    {
        let node = &targets[at];
        let present = lookup.is_test(node.as_str());
        let edges = target_edges(rows, EdgeKind::TestExecution, node.as_str());
        let row = RequiredTest { node: node.clone(), candidate_present: present, execution_edges: edges };
        let ghost before = required@;
        let ghost item = row;
        if present { current.push(node.clone()); } else { retired.push(node.clone()); }
        required.push(row);
        proof {
            assert(before.push(item).map_values(|r: RequiredTest| r.node)
                =~= before.map_values(|r: RequiredTest| r.node).push(item.node));
            assert(targets@.take(at as int + 1) =~= targets@.take(at as int).push(*node));
            before.lemma_filter_push(item, |r: RequiredTest| r.candidate_present == true);
            before.lemma_filter_push(item, |r: RequiredTest| r.candidate_present == false);
        }
        at += 1;
    }
    assert(targets@.take(at as int) =~= targets@);
    TestReport { required, current, retired }
}

/// One FIFO-discovered node and its complete original typed adjacency row.
pub struct ReachedRow<'t, 'a> {
    pub index: usize,
    pub node: &'a str,
    pub outgoing: &'t Vec<&'a Edge>,
}

pub open spec fn row_indices(rows: Seq<ReachedRow>) -> Set<usize> {
    rows.map_values(|row: ReachedRow| row.index).to_set()
}

pub open spec fn row_edges(rows: Seq<ReachedRow>) -> Set<Edge> {
    indexed_union(rows.len() as int, |i: int| outgoing_members(rows[i].outgoing@))
}

pub broadcast proof fn row_edges_membership(rows: Seq<ReachedRow>, edge: Edge)
    ensures (#[trigger] row_edges(rows).contains(edge)) <==>
        exists|i: int| 0 <= i < rows.len()
        && outgoing_members((#[trigger] rows[i]).outgoing@).contains(edge),
{
    let project = |i: int| outgoing_members(rows[i].outgoing@);
    indexed_union_matches(rows.len() as int, project, edge);
    assert(row_edges(rows) == indexed_union(rows.len() as int, project));
    if indexed_union(rows.len() as int, project).contains(edge) {
        let i = choose|i: int| 0 <= i < rows.len() as int && (#[trigger] project(i)).contains(edge);
        assert(0 <= i < rows.len()
        && outgoing_members((rows[i]).outgoing@).contains(edge));
    } else if exists|i: int| 0 <= i < rows.len()
        && outgoing_members((#[trigger] rows[i]).outgoing@).contains(edge) {
        let i = choose|i: int| 0 <= i < rows.len()
        && outgoing_members((#[trigger] rows[i]).outgoing@).contains(edge);
        assert(0 <= i < rows.len() as int && (project(i)).contains(edge));
    }
}

proof fn push_row_edges(rows: Seq<ReachedRow>, row: ReachedRow)
    ensures row_edges(rows.push(row)) == row_edges(rows) + outgoing_members(row.outgoing@),
{
    broadcast use {row_edges_membership};
    assert forall|edge: Edge| row_edges(rows.push(row)).contains(edge) ==
        (row_edges(rows).contains(edge) || outgoing_members(row.outgoing@).contains(edge)) by {
        if row_edges(rows.push(row)).contains(edge) {
            let i = choose|i: int| 0 <= i < rows.push(row).len() &&
                outgoing_members(#[trigger] rows.push(row)[i].outgoing@).contains(edge);
            if i < rows.len() { assert(rows[i] == rows.push(row)[i]); }
        } else if row_edges(rows).contains(edge) {
            let i = choose|i: int| 0 <= i < rows.len() &&
                outgoing_members(#[trigger] rows[i].outgoing@).contains(edge);
            assert(rows.push(row)[i] == rows[i]);
        } else { assert(rows.push(row)[rows.len() as int] == row); }
    }
    assert(row_edges(rows.push(row)) =~= row_edges(rows) + outgoing_members(row.outgoing@));
}

pub open spec fn node_causes(nodes: Map<usize, CauseSet>, node: usize) -> Set<Seq<u8>> {
    if nodes.contains_key(node) { nodes[node].keys().to_set() } else { Set::empty() }
}

/// Merge the FIFO rows from one seed into the sparse set of reached nodes.
/// Rows carry the index into the topology's ordered, unique node names.
pub open spec fn accumulated_causes(before: Map<EdgeKey, Seq<String>>, after: Map<EdgeKey, Seq<String>>,
    added: Set<EdgeKey>, cause: Seq<u8>) -> bool {
    &&& after.dom() == before.dom() + added
    &&& forall|key: EdgeKey| #[trigger] edge_key_causes(after, key) == edge_key_causes(before, key)
        + if added.contains(key) { set![cause] } else { Set::empty() }
    &&& forall|key: EdgeKey| before.contains_key(key) && !added.contains(key) ==> after[key] == before[key]
}

proof fn compose_causes(before: Map<EdgeKey, Seq<String>>, interim: Map<EdgeKey, Seq<String>>,
    after: Map<EdgeKey, Seq<String>>, previous: Set<EdgeKey>, added: Set<EdgeKey>, cause: Seq<u8>)
    requires accumulated_causes(before, interim, previous, cause), accumulated_causes(interim, after, added, cause),
    ensures accumulated_causes(before, after, previous + added, cause),
{
    assert(after.dom() =~= before.dom() + (previous + added));
    assert forall|key: EdgeKey| edge_key_causes(after, key) == edge_key_causes(before, key)
        + if (previous + added).contains(key) { set![cause] } else { Set::empty() } by {
        assert(edge_key_causes(interim, key) == edge_key_causes(before, key)
            + if previous.contains(key) { set![cause] } else { Set::empty() });
        assert(edge_key_causes(after, key) == edge_key_causes(interim, key)
            + if added.contains(key) { set![cause] } else { Set::empty() });
        if added.contains(key) && previous.contains(key) {
            assert((edge_key_causes(before, key) + set![cause]) + set![cause] =~= edge_key_causes(before, key) + set![cause]);
        }
    }
}

pub fn merge_propagation(
    nodes: &mut BTreeMap<usize, CauseSet>, traversed: &mut BTreeMap<Edge, CauseSet>,
    rows: &[ReachedRow], cause: &str,
)
    requires vstd::std_specs::btree::btree_map_inv(old(nodes)), vstd::std_specs::btree::btree_map_inv(old(traversed)),
    ensures vstd::std_specs::btree::btree_map_inv(final(nodes)), vstd::std_specs::btree::btree_map_inv(final(traversed)),
        accumulated_causes(old(traversed).deep_view(), final(traversed).deep_view(), edge_keys(row_edges(rows@)), cause.spec_bytes()),
        final(traversed)@.dom().subset_of(old(traversed)@.dom() + row_edges(rows@)),
        canonical_edges(old(traversed)@.dom() + row_edges(rows@)) ==> {
            &&& final(traversed)@.dom() == old(traversed)@.dom() + row_edges(rows@)
            &&& forall|edge: Edge| #[trigger] edge_causes(final(traversed)@, edge)
                == edge_causes(old(traversed)@, edge) + if row_edges(rows@).contains(edge) {
                    set![cause.spec_bytes()] } else { Set::empty() }
        },
        final(nodes)@.dom() == old(nodes)@.dom() + row_indices(rows@),
        forall|node: usize| #[trigger] node_causes(final(nodes)@, node)
            == node_causes(old(nodes)@, node) + if row_indices(rows@).contains(node) {
                Set::empty().insert(cause.spec_bytes())
            } else { Set::empty() },
{
    broadcast use {row_edges_membership};
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let ghost before = nodes@;
    let ghost original = *traversed;
    let ghost initial_keys = traversed.deep_view();
    let ghost eligible = traversed@.dom() + row_edges(rows@);
    let mut at: usize = 0;
    proof {
        let empty = rows@.take(0);
        assert(row_edges(empty) =~= Set::<Edge>::empty());
        assert(edge_keys(row_edges(empty)) =~= Set::<EdgeKey>::empty());
        assert(initial_keys.dom() =~= initial_keys.dom() + Set::<EdgeKey>::empty());
        assert forall|key: EdgeKey| edge_key_causes(initial_keys, key)
            =~= edge_key_causes(initial_keys, key) + Set::<Seq<u8>>::empty() by {}
    }
    while at < rows.len()
        invariant at <= rows.len(), vstd::std_specs::btree::btree_map_inv(nodes), vstd::std_specs::btree::btree_map_inv(traversed),
            traversed@.dom().subset_of(eligible), row_edges(rows@).subset_of(eligible),
            accumulated_causes(initial_keys, traversed.deep_view(), edge_keys(row_edges(rows@.take(at as int))), cause.spec_bytes()),
            nodes@.dom() == before.dom() + row_indices(rows@.take(at as int)),
            forall|node: usize| #[trigger] node_causes(nodes@, node)
                == node_causes(before, node) + if row_indices(rows@.take(at as int)).contains(node) {
                    Set::empty().insert(cause.spec_bytes())
                } else { Set::empty() },
        decreases rows.len() - at,
    {
        let row = &rows[at];
        let ghost previous = nodes@;
        let mut causes = match nodes.remove(&row.index) {
            Some(causes) => causes,
            None => CauseSet::default(),
        };
        assert(causes.keys().to_set() == node_causes(previous, row.index));
        causes.insert(cause);
        nodes.insert(row.index, causes);
        let ghost previous_edges = traversed.deep_view();
        merge_traversed_causes(traversed, row.outgoing, cause);
        proof {
            let prefix = rows@.take(at as int);
            assert(rows@.take(at as int + 1) =~= prefix.push(*row));
            push_row_edges(prefix, *row);
            let added = outgoing_members(row.outgoing@);
            assert forall|e: Edge| added.contains(e) implies row_edges(rows@).contains(e) by {
                row_edges_membership(rows@, e);
                assert(outgoing_members(rows@[at as int].outgoing@).contains(e));
            }
            outgoing_projection(row.outgoing@);
            row_edges(prefix).lemma_map_union_commute(added, |e: Edge| e.key());
            compose_causes(initial_keys, previous_edges, traversed.deep_view(),
                edge_keys(row_edges(prefix)), edge_keys(added), cause.spec_bytes());
            let indices = prefix.map_values(|r: ReachedRow| r.index);
            assert(prefix.push(*row).map_values(|r: ReachedRow| r.index) =~= indices.push(row.index));
            indices.lemma_push_to_set_commute(row.index);
            assert(row_indices(rows@.take(at as int + 1)) =~= row_indices(prefix).insert(row.index));
            assert forall|node: usize| #[trigger] node_causes(nodes@, node)
                == node_causes(before, node) + if row_indices(rows@.take(at as int + 1)).contains(node) {
                    Set::empty().insert(cause.spec_bytes())
                } else { Set::empty() } by {
                assert(node_causes(previous, node) == node_causes(before, node)
                    + if row_indices(prefix).contains(node) {
                        Set::empty().insert(cause.spec_bytes())
                    } else { Set::empty() });
                if node == row.index {
                    assert(node_causes(nodes@, node) == node_causes(previous, node).insert(cause.spec_bytes()));
                    assert(node_causes(previous, node).insert(cause.spec_bytes())
                        =~= node_causes(before, node) + Set::empty().insert(cause.spec_bytes()));
                } else {
                    assert(node_causes(nodes@, node) == node_causes(previous, node));
                }
            }
        }
        at += 1;
    }
    assert(rows@.take(at as int) =~= rows@);
    proof { if canonical_edges(eligible) {
        lift_canonical_merge(&original, traversed, row_edges(rows@), cause);
    } }
}

pub struct Propagation<'t, 'a> {
    pub rows: Vec<ReachedRow<'t, 'a>>,
    pub predecessors: PredecessorTree,
}

pub open spec fn propagation_rows(
    rows: Seq<ReachedRow>, names: Seq<&str>, edge_rows: Seq<Vec<&Edge>>, order: Seq<usize>,
) -> bool {
    rows.len() == order.len()
        && forall|at: int| 0 <= at < rows.len() ==> {
            let node = #[trigger] order[at];
            node < names.len() && node < edge_rows.len()
                && rows[at].index == node
                && rows[at].node.spec_bytes() == names[node as int].spec_bytes()
                && rows[at].outgoing@ == edge_rows[node as int]@
        }
}

pub open spec fn propagation_names(rows: Seq<ReachedRow>) -> Set<Seq<u8>> {
    indexed_keys(rows.len() as int, |_i: int| true, |i: int| rows[i].node.spec_bytes())
}

pub broadcast proof fn propagation_names_membership(rows: Seq<ReachedRow>, name: Seq<u8>)
    ensures (#[trigger] propagation_names(rows).contains(name)) <==>
        exists|at: int| 0 <= at < rows.len()
        && (#[trigger] rows[at]).node.spec_bytes() == name,
{
    let selected = |_i: int| true;
    let project = |i: int| rows[i].node.spec_bytes();
    indexed_key_matches(rows.len() as int, selected, project, name);
    assert(propagation_names(rows) == indexed_keys(rows.len() as int, selected, project));
    if indexed_keys(rows.len() as int, selected, project).contains(name) {
        let at = choose|at: int| 0 <= at < rows.len() as int && selected(at) && (#[trigger] project(at)) == name;
        assert(0 <= at < rows.len()
        && (rows[at]).node.spec_bytes() == name);
    } else if exists|at: int| 0 <= at < rows.len()
        && (#[trigger] rows[at]).node.spec_bytes() == name {
        let at = choose|at: int| 0 <= at < rows.len()
        && (#[trigger] rows[at]).node.spec_bytes() == name;
        assert(0 <= at < rows.len() as int && selected(at) && (project(at)) == name);
    }
}

pub open spec fn reachable_name(
    names: Seq<&str>, graph: Seq<Vec<usize>>, root: usize, name: Seq<u8>,
) -> bool {
    exists|v: usize| v < names.len() && names[v as int].spec_bytes() == name
        && exists|path: Seq<usize>| walk(graph, path) && path[0] == root && path.last() == v
}

pub open spec fn fifo_predecessors(
    names: Seq<&str>, edge_rows: Seq<Vec<&Edge>>, graph: Seq<Vec<usize>>, root: usize,
) -> Set<PredecessorKey> {
    let state = fifo(graph, root);
    indexed_keys(names.len() as int, |v: int| state.0[v] < names.len(),
        |v: int| (names[v].spec_bytes(), slot_key(edge_rows, state.1[v])))
}

pub broadcast proof fn fifo_predecessors_membership(names: Seq<&str>, edge_rows: Seq<Vec<&Edge>>, graph: Seq<Vec<usize>>, root: usize, entry: PredecessorKey)
    ensures (#[trigger] fifo_predecessors(names, edge_rows, graph, root).contains(entry)) <==>
        { let state = fifo(graph, root); exists|v: int| 0 <= v < names.len()
        && state.0[v] < names.len() && entry == (
            (#[trigger] names[v]).spec_bytes(), slot_key(edge_rows, state.1[v]),
        ) },
{
    let state = fifo(graph, root);
    let selected = |v: int| state.0[v] < names.len();
    let project = |v: int| (names[v].spec_bytes(), slot_key(edge_rows, state.1[v]));
    indexed_key_matches(names.len() as int, selected, project, entry);
    assert(fifo_predecessors(names, edge_rows, graph, root) == indexed_keys(names.len() as int, selected, project));
    if indexed_keys(names.len() as int, selected, project).contains(entry) {
        let v = choose|v: int| 0 <= v < names.len() as int && selected(v) && (#[trigger] project(v)) == entry;
        assert(0 <= v < names.len()
        && state.0[v] < names.len() && entry == (
            (names[v]).spec_bytes(), slot_key(edge_rows, state.1[v]),
        ));
    } else if exists|v: int| 0 <= v < names.len()
        && state.0[v] < names.len() && entry == (
            (#[trigger] names[v]).spec_bytes(), slot_key(edge_rows, state.1[v]),
        ) {
        let v = choose|v: int| 0 <= v < names.len()
        && state.0[v] < names.len() && entry == (
            (#[trigger] names[v]).spec_bytes(), slot_key(edge_rows, state.1[v]),
        );
        assert(0 <= v < names.len() as int && selected(v) && (project(v)) == entry);
    }
}

/// Compose the actual traversal, sparse typed predecessors and consumer rows.
/// The topology constructor supplies these exact row/target relationships.
pub fn propagate<'t, 'a>(topology: &'t Topology<'a>, root: usize) -> (out: Propagation<'t, 'a>)
    requires ordered_names(topology.names@),
        topology.names.len() == topology.edge_rows.len(),
        topology.names.len() == topology.indices.rows.len(),
        valid_graph(topology.indices.rows@), root < topology.names.len(),
        forall|row: int| 0 <= row < topology.edge_rows.len()
            ==> edge_indices_match(topology.names@, topology.edge_rows@[row]@,
                #[trigger] topology.indices.rows@[row]@),
    ensures propagation_rows(out.rows@, topology.names@, topology.edge_rows@,
            fifo(topology.indices.rows@, root).2),
        forall|name: Seq<u8>| propagation_names(out.rows@).contains(name)
            == reachable_name(topology.names@, topology.indices.rows@, root, name),
        predecessor_keys(out.predecessors.view()).to_set()
            == fifo_predecessors(topology.names@, topology.edge_rows@, topology.indices.rows@, root),
        out.rows.len() <= topology.names.len(),
{
    broadcast use {searched_predecessors_membership, propagation_names_membership, fifo_predecessors_membership};
    let search = breadth_first(&topology.indices.rows, root).unwrap();
    proof {
        reveal(complete);
        assert forall|v: int| 0 <= v < topology.names.len()
            && search.distances@[v] < topology.names.len()
            implies match #[trigger] search.parents@[v] {
                Some((from, slot)) => from < topology.edge_rows.len()
                    && slot < topology.edge_rows[from as int].len(),
                None => true,
            } by {
            if let Some((from, slot)) = search.parents@[v] {
                assert(slot < topology.indices.rows@[from as int].len());
                assert(edge_indices_match(topology.names@, topology.edge_rows@[from as int]@,
                    topology.indices.rows@[from as int]@));
            }
        }
    }
    let predecessors = predecessors_from_search(&topology.names, &topology.edge_rows, &search);
    let mut rows: Vec<ReachedRow> = Vec::with_capacity(search.order.len());
    let mut at: usize = 0;
    while at < search.order.len()
        invariant at <= search.order.len(), rows.len() == at,
            topology.names.len() == topology.edge_rows.len(),
            topology.names.len() == topology.indices.rows.len(),
            complete(topology.indices.rows@, root, search),
            forall|i: int| 0 <= i < rows.len() ==> {
                let node = #[trigger] search.order@[i];
                node < topology.names.len() && node < topology.edge_rows.len()
                    && rows@[i].index == node
                    && rows@[i].node.spec_bytes() == topology.names@[node as int].spec_bytes()
                    && rows@[i].outgoing@ == topology.edge_rows@[node as int]@
            },
        decreases search.order.len() - at,
    {
        proof { reveal(complete); }
        let node = search.order[at];
        let name = topology.names[node];
        assert(name.spec_bytes() == topology.names@[node as int].spec_bytes());
        rows.push(ReachedRow { index: node, node: name, outgoing: &topology.edge_rows[node] });
        at += 1;
    }
    proof {
        reveal(complete);
        bounded_queue(search.order@, topology.names.len());
        assert forall|name: Seq<u8>| propagation_names(rows@).contains(name)
            == reachable_name(topology.names@, topology.indices.rows@, root, name) by {
            if propagation_names(rows@).contains(name) {
                let i = choose|i: int| 0 <= i < rows.len() && rows@[i].node.spec_bytes() == name;
                let node = search.order@[i];
                let path = tree_path(topology.indices.rows@, root, search.distances@, search.parents@, node);
                assert(reachable_name(topology.names@, topology.indices.rows@, root, name));
            }
            if reachable_name(topology.names@, topology.indices.rows@, root, name) {
                let node = choose|v: usize| v < topology.names.len()
                    && topology.names@[v as int].spec_bytes() == name
                    && exists|path: Seq<usize>| walk(topology.indices.rows@, path)
                        && path[0] == root && path.last() == v;
                let path = choose|path: Seq<usize>| walk(topology.indices.rows@, path)
                    && path[0] == root && path.last() == node;
                assert(search.distances@[node as int] < topology.names.len());
                assert(search.order@.contains(node));
                let i = choose|i: int| 0 <= i < search.order.len() && search.order@[i] == node;
                assert(rows@[i].node.spec_bytes() == name);
            }
        }
        assert(searched_predecessors(topology.names@, topology.edge_rows@, search, topology.names.len() as int)
            =~= fifo_predecessors(topology.names@, topology.edge_rows@, topology.indices.rows@, root));
    }
    Propagation { rows, predecessors }
}

pub open spec fn seed_topology_matches(topology: &Topology, seeds: Seq<Seed>) -> bool {
    canonical_edges(topology_edges(topology.edge_rows@)) && ordered_names(topology.names@)
        && topology.names.len() == topology.edge_rows.len()
        && topology.names.len() == topology.indices.rows.len()
        && valid_graph(topology.indices.rows@)
        && (forall|row: int| 0 <= row < topology.edge_rows.len()
            ==> edge_indices_match(topology.names@, topology.edge_rows@[row]@,
                #[trigger] topology.indices.rows@[row]@))
        && topology.indices.roots.len() == seeds.len()
        && forall|at: int| 0 <= at < seeds.len() ==> {
            let root = #[trigger] topology.indices.roots@[at];
            root < topology.names.len()
                && topology.names@[root as int].spec_bytes() == seeds[at].key().1
        }
}

/// One actual Seed and the propagation from its corresponding topology root.
pub struct SeedPropagation<'t, 'a> {
    pub seed: &'a Seed,
    pub propagation: Propagation<'t, 'a>,
}

pub open spec fn seed_propagation_matches(
    item: SeedPropagation, topology: &Topology, seeds: Seq<Seed>, at: int,
) -> bool {
    0 <= at < seeds.len() && *item.seed == seeds[at]
        && propagation_rows(item.propagation.rows@, topology.names@, topology.edge_rows@,
            fifo(topology.indices.rows@, topology.indices.roots@[at]).2)
        && (forall|name: Seq<u8>| propagation_names(item.propagation.rows@).contains(name)
            == reachable_name(topology.names@, topology.indices.rows@,
                topology.indices.roots@[at], name))
        && predecessor_keys(item.propagation.predecessors.view()).to_set()
            == fifo_predecessors(topology.names@, topology.edge_rows@,
                topology.indices.rows@, topology.indices.roots@[at])
}

/// Streaming state: every successful step advances exactly one seed position.
/// No zip truncation and no collection of all live propagation rows.
pub struct SeedPropagations<'t, 'a> {
    topology: &'t Topology<'a>,
    seeds: &'a [Seed],
    next: usize,
}

impl<'t, 'a> SeedPropagations<'t, 'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        seed_topology_matches(self.topology, self.seeds@) && self.next <= self.seeds.len()
    }

    pub closed spec fn cursor(&self) -> usize { self.next }
    pub closed spec fn seed_values(&self) -> Seq<Seed> { self.seeds@ }
    pub closed spec fn graph(&self) -> &'t Topology<'a> { self.topology }

    pub fn new(topology: &'t Topology<'a>, seeds: &'a [Seed]) -> (out: Self)
        requires seed_topology_matches(topology, seeds@),
        ensures out.cursor() == 0, out.seed_values() == seeds@, out.graph() == topology,
    {
        Self { topology, seeds, next: 0 }
    }

}

// Each item carries freshly computed propagation rows. The checked next contract
// below describes their contents and seed position without predicting allocations.
#[cfg(verus_keep_ghost)]
impl<'t, 'a> vstd::std_specs::iter::IteratorSpecImpl for SeedPropagations<'t, 'a> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }
    closed spec fn remaining(&self) -> Seq<Self::Item> { Seq::empty() }
    closed spec fn produces(&self) -> Seq<bool> { Seq::empty() }
    open spec fn decrease(&self) -> Option<nat> { Some((self.seed_values().len() - self.cursor()) as nat) }
    open spec fn peek(&self, _index: int) -> Option<Self::Item> { None }
}

impl<'t, 'a> Iterator for SeedPropagations<'t, 'a> {
    type Item = SeedPropagation<'t, 'a>;

    fn next(&mut self) -> (out: Option<Self::Item>)
        ensures final(self).seed_values() == old(self).seed_values(), final(self).graph() == old(self).graph(),
            out.is_none() <==> old(self).cursor() == old(self).seed_values().len(),
            final(self).cursor() == old(self).cursor() + if out.is_some() { 1int } else { 0int },
            out matches Some(item) ==> seed_propagation_matches(
                item, old(self).graph(), old(self).seed_values(), old(self).cursor() as int),
    {
        proof { use_type_invariant(&*self); }
        if self.next == self.seeds.len() { return None; }
        let at = self.next;
        let root = self.topology.indices.roots[at];
        let propagation = propagate(self.topology, root);
        let item = SeedPropagation { seed: &self.seeds[at], propagation };
        self.next = at + 1;
        Some(item)
    }
}

/// Public predecessor-table key, ordered by every byte of the seed ID.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(transparent))]
pub struct PredecessorId(pub String);

impl PredecessorId {
    pub open spec fn key(&self) -> Seq<u8> { vstd::utf8::encode_utf8(self.0@) }
    pub open spec fn same(&self, other: &Self) -> bool { self.key() == other.key() }
    pub open spec fn order_spec(&self, other: &Self) -> Ordering {
        if self.same(other) { Ordering::Equal }
        else if byte_lt(self.key(), other.key()) { Ordering::Less }
        else { Ordering::Greater }
    }
    fn compare(&self, other: &Self) -> (order: Ordering)
        ensures order == self.order_spec(other),
    {
        let r = compare_bytes(self.0.as_str().as_bytes(), other.0.as_str().as_bytes());
        if r < 0 { Ordering::Less } else if r == 0 { Ordering::Equal } else { Ordering::Greater }
    }
}

proof fn id_order_laws(a: &PredecessorId, b: &PredecessorId, c: &PredecessorId)
    ensures (a.order_spec(b) == Ordering::Equal) == a.same(b),
        (a.order_spec(b) == Ordering::Less) == (b.order_spec(a) == Ordering::Greater),
        a.order_spec(b) == Ordering::Less && b.order_spec(c) == Ordering::Less
            ==> a.order_spec(c) == Ordering::Less,
{
    byte_order_facts(a.key(), b.key(), c.key());
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for PredecessorId {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}

impl PartialEq for PredecessorId {
    fn eq(&self, other: &Self) -> (equal: bool)
        ensures equal == self.same(other),
    {
        match self.compare(other) { Ordering::Equal => true, _ => false }
    }
}

impl Eq for PredecessorId {}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::OrdSpecImpl for PredecessorId {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering { self.order_spec(other) }
}

impl Ord for PredecessorId {
    fn cmp(&self, other: &Self) -> (order: Ordering)
        ensures order == self.order_spec(other),
    { self.compare(other) }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for PredecessorId {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(self.order_spec(other))
    }
}

impl PartialOrd for PredecessorId {
    fn partial_cmp(&self, other: &Self) -> (order: Option<Ordering>)
        ensures order == Some(self.order_spec(other)),
    { Some(self.compare(other)) }
}

pub proof fn id_obeys_cmp()
    ensures vstd::laws_cmp::obeys_cmp::<PredecessorId>(),
{
    use vstd::std_specs::cmp::{PartialEqSpec, PartialOrdSpec, OrdSpec};
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    assert forall|a: PredecessorId, b: PredecessorId|
        a.partial_cmp_spec(&b) == Some(Ordering::Less)
            <==> b.partial_cmp_spec(&a) == Some(Ordering::Greater) by {
        id_order_laws(&a, &b, &b);
    }
    assert forall|a: PredecessorId, b: PredecessorId, c: PredecessorId|
        a.partial_cmp_spec(&b) == Some(Ordering::Less)
            && b.partial_cmp_spec(&c) == Some(Ordering::Less)
            implies a.partial_cmp_spec(&c) == Some(Ordering::Less) by {
        id_order_laws(&a, &b, &c);
    }
    assert forall|a: PredecessorId, b: PredecessorId, c: PredecessorId|
        a.partial_cmp_spec(&b) == Some(Ordering::Greater)
            && b.partial_cmp_spec(&c) == Some(Ordering::Greater)
            implies a.partial_cmp_spec(&c) == Some(Ordering::Greater) by {
        id_order_laws(&a, &b, &c);
        id_order_laws(&b, &c, &a);
        id_order_laws(&c, &b, &a);
    }
}

pub struct GraphCauses {
    pub predecessors: BTreeMap<PredecessorId, PredecessorTree>,
    pub nodes: BTreeMap<usize, CauseSet>,
    pub edges: BTreeMap<Edge, CauseSet>,
}

pub open spec fn seed_order(t: &Topology, i: int) -> Seq<usize> {
    fifo(t.indices.rows@, t.indices.roots@[i]).2
}

pub open spec fn seed_edges(t: &Topology, i: int) -> Set<Edge> {
    let order = seed_order(t, i);
    indexed_union(order.len() as int, |k: int| outgoing_members(t.edge_rows@[order[k] as int]@))
}

pub broadcast proof fn seed_edges_membership(t: &Topology, i: int, edge: Edge)
    ensures (#[trigger] seed_edges(t, i).contains(edge)) <==>
        { let order = seed_order(t, i); exists|k: int| 0 <= k < order.len()
        && outgoing_members(t.edge_rows@[#[trigger] order[k] as int]@).contains(edge) },
{
    let order = seed_order(t, i);
    let project = |k: int| outgoing_members(t.edge_rows@[order[k] as int]@);
    indexed_union_matches(order.len() as int, project, edge);
    assert(seed_edges(t, i) == indexed_union(order.len() as int, project));
    if indexed_union(order.len() as int, project).contains(edge) {
        let k = choose|k: int| 0 <= k < order.len() as int && (#[trigger] project(k)).contains(edge);
        assert(0 <= k < order.len()
        && outgoing_members(t.edge_rows@[order[k] as int]@).contains(edge));
    } else if exists|k: int| 0 <= k < order.len()
        && outgoing_members(t.edge_rows@[#[trigger] order[k] as int]@).contains(edge) {
        let k = choose|k: int| 0 <= k < order.len()
        && outgoing_members(t.edge_rows@[#[trigger] order[k] as int]@).contains(edge);
        assert(0 <= k < order.len() as int && (project(k)).contains(edge));
    }
}

proof fn propagation_members(item: &SeedPropagation, t: &Topology, seeds: Seq<Seed>, i: int)
    requires seed_propagation_matches(*item, t, seeds, i),
    ensures row_indices(item.propagation.rows@) == seed_order(t, i).to_set(),
        row_edges(item.propagation.rows@) == seed_edges(t, i),
{
    broadcast use {row_edges_membership, seed_edges_membership};
    let rows = item.propagation.rows@;
    let order = seed_order(t, i);
    assert(rows.map_values(|r: ReachedRow| r.index) =~= order);
    assert forall|edge: Edge| row_edges(rows).contains(edge) == seed_edges(t, i).contains(edge) by {
        if row_edges(rows).contains(edge) {
            let k = choose|k: int| 0 <= k < rows.len()
                && outgoing_members((#[trigger] rows[k]).outgoing@).contains(edge);
            assert(rows[k].outgoing@ == t.edge_rows@[order[k] as int]@);
        } else if seed_edges(t, i).contains(edge) {
            let k = choose|k: int| 0 <= k < order.len()
                && outgoing_members(t.edge_rows@[#[trigger] order[k] as int]@).contains(edge);
            assert(rows[k].outgoing@ == t.edge_rows@[order[k] as int]@);
        }
    }
    assert(row_edges(rows) =~= seed_edges(t, i));
}

pub open spec fn all_causes<K>(seeds: Seq<Seed>, end: int, members: spec_fn(int) -> Set<K>, key: K) -> Set<Seq<u8>> {
    indexed_keys(end, |i: int| members(i).contains(key), |i: int| seeds[i].key().0)
}

pub broadcast proof fn all_causes_membership<K>(seeds: Seq<Seed>, end: int, members: spec_fn(int) -> Set<K>, key: K, id: Seq<u8>)
    ensures (#[trigger] all_causes(seeds, end, members, key).contains(id)) <==>
        exists|i: int| 0 <= i < end && (#[trigger] members(i)).contains(key)
        && seeds[i].key().0 == id,
{
    let selected = |i: int| members(i).contains(key);
    let project = |i: int| seeds[i].key().0;
    indexed_key_matches(end, selected, project, id);
    assert(all_causes(seeds, end, members, key) == indexed_keys(end, selected, project));
    if indexed_keys(end, selected, project).contains(id) {
        let i = choose|i: int| 0 <= i < end && selected(i) && (#[trigger] project(i)) == id;
        assert(0 <= i < end && (members(i)).contains(key)
        && seeds[i].key().0 == id);
    } else if exists|i: int| 0 <= i < end && (#[trigger] members(i)).contains(key)
        && seeds[i].key().0 == id {
        let i = choose|i: int| 0 <= i < end && (#[trigger] members(i)).contains(key)
        && seeds[i].key().0 == id;
        assert(0 <= i < end && selected(i) && (project(i)) == id);
    }
}

pub open spec fn all_members<K>(end: int, members: spec_fn(int) -> Set<K>) -> Set<K> {
    indexed_union(end, members)
}

pub broadcast proof fn all_members_membership<K>(end: int, members: spec_fn(int) -> Set<K>, key: K)
    ensures (#[trigger] all_members(end, members).contains(key)) <==>
        exists|i: int| 0 <= i < end && (#[trigger] members(i)).contains(key),
{
    indexed_union_matches(end, members, key);
}

proof fn next_members<K>(end: int, members: spec_fn(int) -> Set<K>)
    requires 0 <= end,
    ensures all_members(end + 1, members) == all_members(end, members) + members(end),
{
    broadcast use {all_members_membership};
    assert forall|key: K| all_members(end + 1, members).contains(key)
        == (all_members(end, members).contains(key) || members(end).contains(key)) by {
        if all_members(end + 1, members).contains(key) {
            let i = choose|i: int| 0 <= i < end + 1 && (#[trigger] members(i)).contains(key);
            if i < end { assert(all_members(end, members).contains(key)); }
        } else if all_members(end, members).contains(key) {
            let i = choose|i: int| 0 <= i < end && (#[trigger] members(i)).contains(key);
            assert(0 <= i < end + 1);
        }
    }
    assert(all_members(end + 1, members) =~= all_members(end, members) + members(end));
}

proof fn next_causes<K>(seeds: Seq<Seed>, end: int, members: spec_fn(int) -> Set<K>, key: K)
    requires 0 <= end < seeds.len(),
    ensures all_causes(seeds, end + 1, members, key) == all_causes(seeds, end, members, key)
        + if members(end).contains(key) { set![seeds[end].key().0] } else { Set::empty() },
{
    broadcast use {all_causes_membership};
    let added = if members(end).contains(key) { set![seeds[end].key().0] } else { Set::empty() };
    assert forall|id: Seq<u8>| all_causes(seeds, end + 1, members, key).contains(id)
        == (all_causes(seeds, end, members, key).contains(id) || added.contains(id)) by {
        if all_causes(seeds, end + 1, members, key).contains(id) {
            let i = choose|i: int| 0 <= i < end + 1 && (#[trigger] members(i)).contains(key)
                && seeds[i].key().0 == id;
            if i < end { assert(all_causes(seeds, end, members, key).contains(id)); }
        } else if all_causes(seeds, end, members, key).contains(id) {
            let i = choose|i: int| 0 <= i < end && (#[trigger] members(i)).contains(key)
                && seeds[i].key().0 == id;
            assert(0 <= i < end + 1);
        }
    }
    assert(all_causes(seeds, end + 1, members, key) =~= all_causes(seeds, end, members, key) + added);
}

pub open spec fn predecessor_id(seed: Seed) -> PredecessorId { PredecessorId(seed.id) }

pub open spec fn witness_key(seeds: Seq<Seed>, i: int) -> PredecessorId {
    let ids = seeds.map_values(|seed: Seed| seed.key().0);
    let first = ids.index_of_first(seeds[i].key().0).unwrap();
    predecessor_id(seeds[first])
}

proof fn witness_key_first(seeds: Seq<Seed>, i: int) -> (first: int)
    requires 0 <= i < seeds.len(),
    ensures 0 <= first <= i, witness_key(seeds, i) == predecessor_id(seeds[first]),
        witness_key(seeds, i).key() == seeds[i].key().0,
        forall|j: int| 0 <= j < first ==> (#[trigger] seeds[j]).key().0 != seeds[i].key().0,
{
    let ids = seeds.map_values(|seed: Seed| seed.key().0);
    let id = seeds[i].key().0;
    assert(ids[i] == id);
    ids.index_of_first_ensures(id);
    let first = ids.index_of_first(id).unwrap();
    assert(first <= i);
    assert forall|j: int| 0 <= j < first implies (#[trigger] seeds[j]).key().0 != id by { assert(ids[j] != id); }
    first
}

pub open spec fn seed_predecessor_rows(t: &Topology, i: int) -> Set<PredecessorKey> {
    fifo_predecessors(t.names@, t.edge_rows@, t.indices.rows@, t.indices.roots@[i])
}

pub open spec fn owns_witness(seeds: Seq<Seed>, end: int, i: int) -> bool {
    0 <= i < end && forall|later: int| i < later < end
        && (#[trigger] seeds[later]).key().0 == seeds[i].key().0
        ==> seeds[later].key().1 == seeds[i].key().1
}

pub open spec fn witness_table(table: Map<PredecessorId, PredecessorTree>, t: &Topology, seeds: Seq<Seed>, end: int) -> bool {
    (forall|key: PredecessorId| table.dom().contains(key) <==>
        exists|i: int| 0 <= i < end && (#[trigger] witness_key(seeds, i)) == key)
    && forall|i: int| owns_witness(seeds, end, i) ==> {
        let key = (#[trigger] witness_key(seeds, i));
        table.dom().contains(key) && predecessor_keys(table[key].view()).to_set() == seed_predecessor_rows(t, i)
    }
}

proof fn same_root_rows(t: &Topology, seeds: Seq<Seed>, i: int, j: int)
    requires seed_topology_matches(t,seeds), 0 <= i < seeds.len(), 0 <= j < seeds.len(),
        seeds[i].key().1 == seeds[j].key().1,
    ensures seed_predecessor_rows(t,i) == seed_predecessor_rows(t,j),
{
    let a = t.indices.roots@[i];
    let b = t.indices.roots@[j];
    assert(t.names@[a as int].spec_bytes() == t.names@[b as int].spec_bytes());
    if a != b { byte_lt_strict(t.names@[a as int].spec_bytes(), t.names@[b as int].spec_bytes()); }
}

fn store_witness(table: &mut BTreeMap<PredecessorId, PredecessorTree>, id: PredecessorId, tree: PredecessorTree,
    Ghost(seeds): Ghost<Seq<Seed>>, Ghost(at): Ghost<int>, Ghost(t): Ghost<&Topology>)
    requires vstd::std_specs::btree::btree_map_inv(old(table)), 0 <= at < seeds.len(),
        id == predecessor_id(seeds[at]), witness_table(old(table)@, t, seeds, at),
    ensures vstd::std_specs::btree::btree_map_inv(final(table)),
        final(table)@ == old(table)@.insert(witness_key(seeds, at), tree),
{
    proof { id_obeys_cmp(); }
    let ghost before = table@;
    let ghost wanted = witness_key(seeds, at);
    let ghost first = witness_key_first(seeds, at);
    let replaced = table.insert(id, tree);
    proof {
        use vstd::std_specs::cmp::OrdSpec;
        if replaced is Some {
            let stored = choose|k: PredecessorId| before.contains_key(k) && id.cmp_spec(&k) is Equal
                && before[k] == replaced.unwrap() && table@ == before.insert(k, tree);
            let j = choose|j: int| 0 <= j < at && (#[trigger] witness_key(seeds, j)) == stored;
            witness_key_first(seeds, j);
            assert(seeds[j].key().0 == seeds[at].key().0);
            assert(stored == wanted);
        } else if first < at {
            assert(witness_key(seeds, first) == wanted);
            assert(before.contains_key(wanted));
            assert(id.cmp_spec(&wanted) is Equal);
        } else { assert(id == wanted); }
    }
}

proof fn publish_witness(table: Map<PredecessorId, PredecessorTree>, t: &Topology, seeds: Seq<Seed>, at: int, tree: PredecessorTree)
    requires seed_topology_matches(t,seeds), 0 <= at < seeds.len(),
        witness_table(table,t,seeds,at), predecessor_keys(tree.view()).to_set() == seed_predecessor_rows(t,at),
    ensures witness_table(table.insert(witness_key(seeds,at),tree),t,seeds,at+1),
{
    let key = witness_key(seeds,at);
    let next = table.insert(key,tree);
    assert forall|k: PredecessorId| #[trigger] next.dom().contains(k) <==>
        exists|i: int| 0 <= i < at+1 && (#[trigger] witness_key(seeds,i)) == k by {
        if k == key { assert(witness_key(seeds,at) == k); }
        if next.dom().contains(k) && k != key {
            let i = choose|i:int| 0 <= i < at && witness_key(seeds,i) == k;
            assert(witness_key(seeds,i) == k);
        }
        if exists|i: int| 0 <= i < at+1 && witness_key(seeds,i) == k {
            let i = choose|i:int| 0 <= i < at+1 && witness_key(seeds,i) == k;
            if i < at { assert(table.dom().contains(k)); }
        }
    }
    assert forall|i: int| owns_witness(seeds,at+1,i) implies {
        let k = (#[trigger] witness_key(seeds,i));
        next.dom().contains(k) && predecessor_keys(next[k].view()).to_set() == seed_predecessor_rows(t,i)
    } by {
        if i < at {
            witness_key_first(seeds,i);
            witness_key_first(seeds,at);
            assert(owns_witness(seeds,at,i));
            if witness_key(seeds,i) == key { same_root_rows(t,seeds,i,at); }
        }
    }
}

/// Fold the actual indexed FIFO results of all supplied seeds, preserving sparse maps and streaming trees.
proof fn canonical_subset(all: Set<Edge>, selected: Set<Edge>)
    requires canonical_edges(all), selected.subset_of(all),
    ensures canonical_edges(selected),
{
    assert forall|e: Edge, f: Edge| selected.contains(e) && selected.contains(f)
        && (#[trigger] e.key()) == (#[trigger] f.key()) implies e == f by {
        assert(all.contains(e) && all.contains(f));
    }
}

proof fn visited_rows_within(rows: Seq<ReachedRow>, names: Seq<&str>, edge_rows: Seq<Vec<&Edge>>, order: Seq<usize>)
    requires propagation_rows(rows, names, edge_rows, order),
    ensures row_edges(rows).subset_of(topology_edges(edge_rows)),
{
    assert forall|edge: Edge| row_edges(rows).contains(edge) implies topology_edges(edge_rows).contains(edge) by {
        row_edges_membership(rows, edge);
        let r = choose|r: int| 0 <= r < rows.len() && outgoing_members((#[trigger] rows[r]).outgoing@).contains(edge);
        let index = order[r];
        assert(rows[r].outgoing@ == edge_rows[index as int]@);
        row_in_topology(edge_rows, index as int);
    }
}

pub fn collect_causes(t: &Topology, seeds: &[Seed]) -> (out: GraphCauses)
    requires seed_topology_matches(t, seeds@),
    ensures vstd::std_specs::btree::btree_map_inv(&out.nodes), vstd::std_specs::btree::btree_map_inv(&out.edges),
        witness_table(out.predecessors@,t,seeds@,seeds.len() as int),
        forall|node: usize| out.nodes@.contains_key(node) ==> node < t.names.len(),
        out.nodes@.dom() == all_members(seeds.len() as int, |i: int| seed_order(t, i).to_set()),
        out.edges@.dom() == all_members(seeds.len() as int, |i: int| seed_edges(t, i)),
        forall|node: usize| #[trigger] node_causes(out.nodes@, node) == all_causes(seeds@,
            seeds.len() as int, |i: int| seed_order(t, i).to_set(), node),
        forall|edge: Edge| #[trigger] edge_causes(out.edges@, edge) == all_causes(seeds@,
            seeds.len() as int, |i: int| seed_edges(t, i), edge),
{
    broadcast use {row_edges_membership, seed_edges_membership, all_causes_membership, all_members_membership};
    proof { id_obeys_cmp(); }
    let mut predecessors = BTreeMap::new();
    let mut nodes = BTreeMap::new();
    let mut edges = BTreeMap::new();
    let mut propagations = SeedPropagations::new(t, seeds);
    let ghost visits = |i: int| seed_order(t, i).to_set();
    let ghost outgoing = |i: int| seed_edges(t, i);
    loop
        invariant vstd::std_specs::btree::btree_map_inv(&nodes), vstd::std_specs::btree::btree_map_inv(&edges),
            vstd::std_specs::btree::btree_map_inv(&predecessors), edges@.dom().subset_of(topology_edges(t.edge_rows@)),
            seed_topology_matches(t,seeds@), vstd::laws_cmp::obeys_cmp::<PredecessorId>(),
            witness_table(predecessors@,t,seeds@,propagations.cursor() as int),
            visits == (|i: int| seed_order(t, i).to_set()), outgoing == (|i: int| seed_edges(t, i)),
            propagations.graph() == t, propagations.seed_values() == seeds@,
            propagations.cursor() <= seeds.len(),
            forall|node: usize| nodes@.contains_key(node) ==> node < t.names.len(),
            nodes@.dom() == all_members(propagations.cursor() as int, visits),
            edges@.dom() == all_members(propagations.cursor() as int, outgoing),
            forall|key: usize| #[trigger] node_causes(nodes@, key)
                == all_causes(seeds@, propagations.cursor() as int, visits, key),
            forall|key: Edge| #[trigger] edge_causes(edges@, key)
                == all_causes(seeds@, propagations.cursor() as int, outgoing, key),
        decreases seeds.len() - propagations.cursor(),
    {
        let ghost at = propagations.cursor() as int;
        let item = match propagations.next() { Some(item) => item, None => {
            assert(at == seeds.len());
            return GraphCauses { nodes, edges, predecessors };
        }};
        proof { propagation_members(&item, t, seeds@, at); }
        assert(row_indices(item.propagation.rows@) == visits(at));
        assert(row_edges(item.propagation.rows@) == outgoing(at));
        let cause = item.seed.id.as_str();
        assert(cause.spec_bytes() == seeds@[at].key().0);
        let ghost old_nodes = nodes@;
        let ghost old_edges = edges@;
        proof {
            visited_rows_within(item.propagation.rows@, t.names@, t.edge_rows@, seed_order(t,at));
            assert((edges@.dom() + row_edges(item.propagation.rows@)).subset_of(topology_edges(t.edge_rows@)));
            canonical_subset(topology_edges(t.edge_rows@), edges@.dom() + row_edges(item.propagation.rows@));
        }
        merge_propagation(&mut nodes, &mut edges, &item.propagation.rows, cause);
        proof {
            next_members(at, visits);
            next_members(at, outgoing);
            assert forall|key: usize| #[trigger] node_causes(nodes@, key)
                == all_causes(seeds@, at + 1, visits, key) by {
                next_causes(seeds@, at, visits, key);
                assert(node_causes(old_nodes, key) == all_causes(seeds@, at, visits, key));
            }
            assert forall|key: Edge| #[trigger] edge_causes(edges@, key)
                == all_causes(seeds@, at + 1, outgoing, key) by {
                next_causes(seeds@, at, outgoing, key);
                assert(edge_causes(old_edges, key) == all_causes(seeds@, at, outgoing, key));
            }
        }
        proof {
            let rows = item.propagation.rows@;
            assert forall|node: usize| nodes@.contains_key(node) implies node < t.names.len() by {
                if !old_nodes.contains_key(node) {
                    let k = choose|k: int| 0 <= k < rows.len() && rows[k].index == node;
                    assert(seed_order(t,at)[k] == node);
                }
            }
        }
        proof { publish_witness(predecessors@, t, seeds@, at, item.propagation.predecessors); }
        let id = PredecessorId(item.seed.id.clone());
        assert(id == predecessor_id(seeds@[at]));
        store_witness(&mut predecessors, id, item.propagation.predecessors, Ghost(seeds@), Ghost(at), Ghost(t));
    }
}

/// Public name-to-seeds table, using the graph's verified byte ordering.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(transparent))]
pub struct ReachedNodes {
    pub(crate) entries: BTreeMap<PredecessorId, CauseSet>,
}
impl ReachedNodes {
    pub closed spec fn view(&self) -> Map<PredecessorId,CauseSet> { self.entries@ }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, serde::Serialize, serde::Deserialize))]
pub struct Closure {
    pub reached: ReachedNodes,
    pub predecessors: BTreeMap<PredecessorId, PredecessorTree>,
    pub traversed: Vec<TraversedEdge>,
}

/// Preserve the exact ordered edge/cause pairs exposed to the test selector.
pub open spec fn public_pairs(rows: Seq<TraversedEdge>) -> Seq<(Edge, Seq<Seq<u8>>)> {
    rows.map(|_idx: int, r: TraversedEdge| (r.edge, r.seeds.keys()))
}

pub fn traversed_rows(edges: &BTreeMap<Edge, CauseSet>) -> (out: Vec<TraversedEdge>)
    requires vstd::std_specs::btree::btree_map_wf(edges),
    ensures
        public_pairs(out@).to_set() == edges@.kv_pairs().map(
            |pair: (Edge, CauseSet)| (pair.0, pair.1.keys())),
        vstd::std_specs::btree::increasing_seq(out@.map(|_i: int, row: TraversedEdge| row.edge)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { edge_obeys_cmp(); }
    let it = edges.iter();
    let ghost entries = vstd::std_specs::iter::IteratorSpec::remaining(&it).unref();
    proof {
        let items = vstd::std_specs::iter::IteratorSpec::remaining(&it);
        assert(entries.map(|_i:int,p:(Edge,CauseSet)| p.0) =~= items.map_values(|p:(&Edge,&CauseSet)| *p.0));
    }
    let mut rows: Vec<TraversedEdge> = Vec::with_capacity(edges.len());
    for pair in cursor: it
        invariant
            cursor.seq().unref() == entries,
            rows.len() == cursor.index(),
            forall|i: int| 0 <= i < rows.len() ==>
                (#[trigger] rows@[i]).edge == entries[i].0 && rows@[i].seeds.keys() == entries[i].1.keys(),
    {
        let (edge, causes) = pair;
        let ghost old_rows = rows@;
        rows.push(TraversedEdge { edge: edge.clone(), seeds: causes.clone() });
        proof {
            assert forall|i: int| 0 <= i < rows.len() implies
                (#[trigger] rows@[i]).edge == entries[i].0 && rows@[i].seeds.keys() == entries[i].1.keys() by {
                if i < old_rows.len() { assert(rows@[i] == old_rows[i]); }
            }
        }
    }
    proof {
        assert(rows@.map(|_i: int, row: TraversedEdge| row.edge)
            =~= entries.map(|_i: int, pair: (Edge, CauseSet)| pair.0));
        assert(public_pairs(rows@) =~= entries.map(
            |_idx: int, pair: (Edge, CauseSet)| (pair.0, pair.1.keys())));
        assert(public_pairs(rows@).to_set() =~= edges@.kv_pairs().map(
            |pair: (Edge, CauseSet)| (pair.0, pair.1.keys()))) by {
            assert forall|pair: (Edge, Seq<Seq<u8>>)| public_pairs(rows@).to_set().contains(pair)
                <==> edges@.kv_pairs().map(|kv: (Edge, CauseSet)| (kv.0, kv.1.keys())).contains(pair) by {
                if public_pairs(rows@).to_set().contains(pair) {
                    let i = choose|i: int| 0 <= i < entries.len() && public_pairs(rows@)[i] == pair;
                    assert(entries.to_set().contains(entries[i]));
                } else if edges@.kv_pairs().map(|kv: (Edge, CauseSet)| (kv.0, kv.1.keys())).contains(pair) {
                    let kv = choose|kv: (Edge, CauseSet)| edges@.kv_pairs().contains(kv)
                        && (kv.0, kv.1.keys()) == pair;
                    let i = choose|i: int| 0 <= i < entries.len() && entries[i] == kv;
                    assert(public_pairs(rows@)[i] == pair);
                }
            }
        }
    }
    rows
}

pub open spec fn visited_edge(t: &Topology, count: int, edge: Edge) -> bool {
    all_members(count, |i: int| seed_edges(t,i)).contains(edge)
}

/// Every publicly reported node name carries exactly the IDs of all seeds that reach it.
pub open spec fn reached_by_seed(t: &Topology, seeds: Seq<Seed>) -> Set<(Seq<u8>, Set<Seq<u8>>)> {
    let visits = |i: int| seed_order(t, i).to_set();
    all_members(seeds.len() as int, visits).filter(|i: usize| i < t.names.len()).map(|i: usize|
        (t.names@[i as int].spec_bytes(), all_causes(seeds, seeds.len() as int, visits, i)))
}

/// The same topology must justify the roots, reached nodes and witnesses.
pub open spec fn closure_matches(t: &Topology, edges: Seq<UnionEdge>, seeds: Seq<Seed>, result: Closure) -> bool {
    &&& seed_topology_matches(t, seeds)
    &&& name_members(t.names@) == endpoint_names(edges) + seed_node_names(seeds)
    &&& forall|row: int| 0 <= row < t.edge_rows.len() ==>
        source_row_matches(#[trigger] t.edge_rows@[row]@, edges, t.names@[row].spec_bytes())
    &&& witness_table(result.predecessors@, t, seeds, seeds.len() as int)
    &&& reached_rows(result.reached.view()) == reached_by_seed(t, seeds)
    &&& forall|edge: Edge| #[trigger] visited_edge(t, seeds.len() as int, edge)
        <==> exists|at: int| 0 <= at < result.traversed.len() && (#[trigger] result.traversed@[at]).edge == edge
}

pub fn closure_for_bound_roots<'a>(edges: &'a [UnionEdge], seeds: &'a [Seed]) -> (out: Closure)
    ensures exists|t: Topology<'a>| #[trigger] closure_matches(&t, edges@, seeds@, out),
{
    let topology = seed_topology(edges, seeds);
    let result = publish_closure(&topology, seeds);
    assert(closure_matches(&topology, edges@, seeds@, result));
    result
}

pub fn publish_closure(t: &Topology, seeds: &[Seed]) -> (out: Closure)
    requires seed_topology_matches(t,seeds@),
    ensures witness_table(out.predecessors@,t,seeds@,seeds.len() as int),
        reached_rows(out.reached.view()) == reached_by_seed(t,seeds@),
        vstd::std_specs::btree::increasing_seq(out.traversed@.map(|i: int, row: TraversedEdge| row.edge)),
        forall|edge: Edge| #[trigger] visited_edge(t, seeds.len() as int, edge)
            <==> exists|at: int| 0 <= at < out.traversed.len() && (#[trigger] out.traversed@[at]).edge == edge,
        forall|at: int| 0 <= at < out.traversed.len() ==> {
            let row = #[trigger] out.traversed@[at];
            row.seeds.keys().to_set() == all_causes(seeds@, seeds.len() as int,
                |i: int| seed_edges(t,i), row.edge)
        },
        compatible_seed_ids(seeds@) ==> forall|i:int| 0 <= i < seeds.len() ==> {
            let key = (#[trigger] witness_key(seeds@,i as int));
            out.predecessors@.dom().contains(key)
                && predecessor_keys(out.predecessors@[key].view()).to_set() == seed_predecessor_rows(t,i)
        },
{
    broadcast use {seed_edges_membership, all_causes_membership, all_members_membership};
    let causes = collect_causes(t,seeds);
    let reached = named_nodes(&t.names, &causes.nodes);
    proof {
        let visits = |i: int| seed_order(t,i).to_set();
        let nodes = causes.nodes@;
        let members = all_members(seeds.len() as int, visits);
        let indexed = |p: (usize, CauseSet)| (t.names@[p.0 as int].spec_bytes(), p.1.keys().to_set());
        let reached_at = |i: usize| (t.names@[i as int].spec_bytes(), all_causes(seeds@,seeds.len() as int,visits,i));
        assert(members.filter(|i:usize| i < t.names.len()) =~= members);
        assert forall |pair: (Seq<u8>,Set<Seq<u8>>)| named_members(t.names@,nodes).contains(pair)
            <==> reached_by_seed(t,seeds@).contains(pair) by {
            if named_members(t.names@,nodes).contains(pair) {
                let p = choose|p: (usize,CauseSet)| nodes.kv_pairs().contains(p) && indexed(p) == pair;
                assert(nodes.contains_key(p.0) && nodes[p.0] == p.1);
                assert(node_causes(nodes,p.0) == all_causes(seeds@,seeds.len() as int,visits,p.0));
                assert(members.contains(p.0) && reached_at(p.0) == pair);
            } else if reached_by_seed(t,seeds@).contains(pair) {
                let i = choose|i: usize| members.contains(i) && reached_at(i) == pair;
                let p = (i,nodes[i]);
                assert(node_causes(nodes,i) == all_causes(seeds@,seeds.len() as int,visits,i));
                assert(nodes.kv_pairs().contains(p) && indexed(p) == pair);
            }
        }
        assert(named_members(t.names@,nodes) =~= reached_by_seed(t,seeds@));
    }
    let traversed = traversed_rows(&causes.edges);
    let out = Closure { reached: ReachedNodes { entries: reached }, traversed, predecessors: causes.predecessors };
    proof {
        let source = causes.edges@;
        let pairs = public_pairs(out.traversed@);
        let convert = |kv: (Edge, CauseSet)| (kv.0, kv.1.keys());
        assert forall|i: int| 0 <= i < out.traversed.len() implies {
            let row = #[trigger] out.traversed@[i];
            source.contains_key(row.edge) && row.seeds.keys() == source[row.edge].keys()
        } by {
            let pair = pairs[i];
            assert(pairs.to_set().contains(pair));
            let kv = choose|kv: (Edge, CauseSet)| source.kv_pairs().contains(kv) && convert(kv) == pair;
            assert(source.contains_key(kv.0) && source[kv.0] == kv.1);
        }
        assert forall|edge: Edge| #[trigger] visited_edge(t, seeds.len() as int, edge)
            <==> exists|at: int| 0 <= at < out.traversed.len() && (#[trigger] out.traversed@[at]).edge == edge by {
            if source.contains_key(edge) {
                let pair = (edge,source[edge].keys());
                assert(source.kv_pairs().contains((edge,source[edge])));
                assert(pairs.to_set().contains(pair));
                let i = choose|i: int| 0 <= i < pairs.len() && pairs[i] == pair;
                assert(out.traversed@[i].edge == edge);
            }
        }
        assert forall|at: int| 0 <= at < out.traversed.len() implies {
            let row = #[trigger] out.traversed@[at];
            row.seeds.keys().to_set() == all_causes(seeds@, seeds.len() as int,
                |i: int| seed_edges(t,i), row.edge)
        } by {
            let edge = out.traversed@[at].edge;
            assert(edge_causes(source,edge) == all_causes(seeds@, seeds.len() as int, |i: int| seed_edges(t,i), edge));
        }
        if compatible_seed_ids(seeds@) {
            assert forall|i:int| 0 <= i < seeds.len() implies {
                let key = (#[trigger] witness_key(seeds@,i));
                out.predecessors@.dom().contains(key)
                    && predecessor_keys(out.predecessors@[key].view()).to_set() == seed_predecessor_rows(t,i)
            } by { public_seed_witness(&out,t,seeds@,i); }
        }
    }
    out
}

pub open spec fn compatible_seed_ids(seeds: Seq<Seed>) -> bool {
    forall|left: int, right: int| 0 <= left < right < seeds.len()
        && seeds[left].key().0 == seeds[right].key().0
        ==> seeds[left].key().1 == seeds[right].key().1
}

/// For each actually admitted input position the returned public field holds its exact FIFO tree.
pub proof fn public_seed_witness(out: &Closure, t: &Topology, seeds: Seq<Seed>, i: int)
    requires 0 <= i < seeds.len(), compatible_seed_ids(seeds),
        witness_table(out.predecessors@,t,seeds,seeds.len() as int),
    ensures out.predecessors@.dom().contains(witness_key(seeds,i)),
        predecessor_keys(out.predecessors@[witness_key(seeds,i)].view()).to_set() == seed_predecessor_rows(t,i),
{
    assert(owns_witness(seeds,seeds.len() as int,i));
}

/// Return two input positions if a public predecessor key denotes two different roots.
pub fn conflicting_seed_roots(seeds: &[Seed]) -> (out: Option<(usize, usize)>)
    ensures match out {
        Some((left, right)) => left < right < seeds.len()
            && seeds@[left as int].key().0 == seeds@[right as int].key().0
            && seeds@[left as int].key().1 != seeds@[right as int].key().1,
        None => compatible_seed_ids(seeds@),
    },
{
    broadcast use {name_members_membership};
    let mut ids: Vec<&str> = Vec::with_capacity(seeds.len());
    let mut at: usize = 0;
    while at < seeds.len()
        invariant at <= seeds.len(), ids.len() == at,
            forall|k: int| 0 <= k < at ==> (#[trigger] ids@[k]).spec_bytes() == seeds@[k].key().0,
        decreases seeds.len() - at,
    {
        ids.push(seeds[at].id.as_str());
        at += 1;
    }
    let names = name_inventory(&ids);
    let mut owners: Vec<Option<usize>> = vec![None; names.len()];
    at = 0;
    while at < seeds.len()
        invariant at <= seeds.len(), ids.len() == seeds.len(),
            forall|k: int| 0 <= k < seeds.len() ==> (#[trigger] ids@[k]).spec_bytes() == seeds@[k].key().0,
            owners.len() == names.len(), ordered_names(names@), name_members(names@) == name_members(ids@),
            forall|slot: int| 0 <= slot < owners.len() && (#[trigger] owners@[slot]) is Some ==> {
                let first = owners@[slot]->Some_0;
                first < at && seeds@[first as int].key().0 == names@[slot].spec_bytes()
            },
            forall|slot: int, k: int| 0 <= slot < owners.len() && 0 <= k < at
                && (#[trigger] names@[slot]).spec_bytes() == (#[trigger] seeds@[k]).key().0
                ==> owners@[slot] is Some && seeds@[owners@[slot]->Some_0 as int].key().1 == seeds@[k].key().1,
        decreases seeds.len() - at,
    {
        let id = ids[at];
        proof { name_members_membership(ids@, id.spec_bytes()); }
        assert(ids@[at as int].spec_bytes() == id.spec_bytes());
        assert(name_members(ids@).contains(id.spec_bytes()));
        let slot = name_index(&names, id).unwrap();
        proof {
            assert forall|j: int| 0 <= j < names.len() && j != slot implies
                (#[trigger] names@[j]).spec_bytes() != id.spec_bytes() by {
                if names@[j].spec_bytes() == id.spec_bytes() { byte_lt_strict(id.spec_bytes(), id.spec_bytes()); }
            }
        }
        if let Some(first) = owners[slot] {
            if compare_bytes(seeds[first].node.as_str().as_bytes(), seeds[at].node.as_str().as_bytes()) != 0 {
                return Some((first, at));
            }
        } else {
            owners[slot] = Some(at);
        }
        at += 1;
    }
    assert forall|left: int, right: int| 0 <= left < right < seeds.len()
        && seeds@[left].key().0 == seeds@[right].key().0 implies
        seeds@[left].key().1 == seeds@[right].key().1 by {
        let id = ids@[left].spec_bytes();
        assert(name_members(ids@).contains(id));
        let slot = choose|i: int| 0 <= i < names.len() && names@[i].spec_bytes() == id;
        assert(names@[slot].spec_bytes() == seeds@[right].key().0);
    }
    None
}

/// 按完整 ID 借用首个起点；未找到时不提供替代起点。
pub fn seed_by_id<'a>(seeds: &'a [Seed], id: &str) -> (out: Option<&'a Seed>)
    ensures
        out.is_some() <==> exists|at: int| 0 <= at < seeds.len()
            && seeds@[at].id@ == id@,
        out matches Some(seed) ==> exists|at: int| 0 <= at < seeds.len()
            && *seed == seeds@[at] && seed.id@ == id@
            && forall|before: int| 0 <= before < at
                ==> seeds@[before].id@ != id@,
{
    let mut at: usize = 0;
    while at < seeds.len()
        invariant at <= seeds.len(),
            forall|before: int| 0 <= before < at
                ==> seeds@[before].id@ != id@,
        decreases seeds.len() - at,
    {
        if compare_bytes(seeds[at].id.as_str().as_bytes(), id.as_bytes()) == 0 {
            assert(seeds@[at as int].key().0 == id.spec_bytes());
            proof {
                vstd::utf8::encode_utf8_decode_utf8(seeds@[at as int].id@);
                vstd::utf8::encode_utf8_decode_utf8(id@);
            }
            return Some(&seeds[at]);
        }
        at += 1;
    }
    None
}

}
