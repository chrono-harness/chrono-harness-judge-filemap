//! The graph ties changed paths to the consumers declared by the host.
//! Finite union/closure mechanics. Callers own endpoint validation, seeds and extra selections.
#![allow(unexpected_cfgs)]

pub mod named {
    #[cfg(verus_keep_ghost)]
    use super::super::{CauseSet, PredecessorId, byte_lt, id_obeys_cmp, ordered_names};
    #[cfg(not(verus_keep_ghost))]
    use crate::verified_graph::{CauseSet, PredecessorId};
    use std::collections::BTreeMap;
    use vstd::prelude::*;
    #[cfg(verus_keep_ghost)]
    use vstd::{std_specs::cmp::OrdSpec, string::StringSliceAdditionalSpecFns};

    verus! {

    spec fn named_entries(names: Seq<&str>, entries: Seq<(usize, CauseSet)>) -> Set<(Seq<u8>, Set<Seq<u8>>)> {
        entries.map_values(|p:(usize, CauseSet)| (names[p.0 as int].spec_bytes(), p.1.keys().to_set())).to_set()
    }
    pub open spec fn reached_rows(m: Map<PredecessorId, CauseSet>) -> Set<(Seq<u8>, Set<Seq<u8>>)> {
        m.kv_pairs().map(|p:(PredecessorId, CauseSet)| (p.0.key(),p.1.keys().to_set()))
    }
    pub open spec fn named_members(names: Seq<&str>, nodes: Map<usize,CauseSet>) -> Set<(Seq<u8>, Set<Seq<u8>>)> {
        nodes.kv_pairs().map(|p:(usize, CauseSet)| (names[p.0 as int].spec_bytes(), p.1.keys().to_set()))
    }
    proof fn pair_membership<K, V>(map: Map<K, V>, pair: (K, V))
        ensures map.kv_pairs().contains(pair) == map.contains_pair(pair.0, pair.1),
    {
        let project = |key: K| (key, map[key]);
        map.dom().lemma_map_contains(project, pair);
        assert(map.kv_pairs() == map.dom().map(project));
        if map.kv_pairs().contains(pair) {
            let key = choose|key: K| map.dom().contains(key) && pair == project(key);
            assert(key == pair.0);
        } else if map.contains_pair(pair.0, pair.1) {
            assert(project(pair.0) == pair);
        }
    }
    pub fn named_nodes(names: &[&str], nodes: &BTreeMap<usize,CauseSet>) -> (out: BTreeMap<PredecessorId,CauseSet>)
        requires vstd::std_specs::btree::btree_map_wf(nodes), ordered_names(names@), forall |i:usize| nodes@.contains_key(i) ==> i < names.len(),
        ensures reached_rows(out@) == named_members(names@,nodes@),
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        proof { id_obeys_cmp(); }
        let mut out: BTreeMap<PredecessorId, CauseSet> = BTreeMap::new();
        let it = nodes.iter(); let ghost entries = vstd::std_specs::iter::IteratorSpec::remaining(&it).unref();
        proof {
            let items = vstd::std_specs::iter::IteratorSpec::remaining(&it);
            assert(entries.map(|_i:int,p:(usize,CauseSet)| p.0) =~= items.map_values(|p:(&usize,&CauseSet)| *p.0));
        }
        for pair in cursor: it
            invariant vstd::std_specs::btree::btree_map_inv(&out), vstd::laws_cmp::obeys_cmp::<PredecessorId>(), cursor.seq().unref() == entries, entries.to_set()==nodes@.kv_pairs(),
                vstd::std_specs::btree::increasing_seq(entries.map(|_i:int,p:(usize,CauseSet)| p.0)),
                ordered_names(names@),
                forall |i:usize| nodes@.contains_key(i) ==> i < names.len(),
                reached_rows(out@) == named_entries(names@,entries.take(cursor.index())),
        {
            let (index,causes)=pair;
            let ghost pos=cursor.index();
            proof {
                assert(entries[pos] == (*index,*causes));
                assert(entries.to_set().contains(entries[pos]));
            }
            let label=PredecessorId(names[*index].to_string()); let ghost key=label;
            let ghost before=out@;
            proof {
                assert forall|prior: PredecessorId| before.contains_key(prior) implies !(key.cmp_spec(&prior) is Equal) by {
                    if key.cmp_spec(&prior) is Equal {
                        let prev=(prior, before[prior]);
                        assert(before.kv_pairs().contains(prev));
                        assert(reached_rows(before).contains((prior.key(),before[prior].keys().to_set())));
                        let vals=entries.take(pos).map_values(|p:(usize,CauseSet)| (names@[p.0 as int].spec_bytes(),p.1.keys().to_set()));
                        assert(vals.to_set().contains((prior.key(),before[prior].keys().to_set())));
                        let j=choose|j:int| 0<=j<vals.len() && vals[j]==(prior.key(),before[prior].keys().to_set());
                        let keys=entries.map(|_i:int,p:(usize,CauseSet)|p.0);
                        vstd::std_specs::btree::axiom_increasing_seq_meaning(keys);
                        assert(0 <= j < pos < keys.len());
                        assert(keys[j].cmp_spec(&keys[pos]) is Less);
                        assert(keys[j] < keys[pos]);
                        assert(names@[keys[j] as int].spec_bytes() == key.key());
                        assert(byte_lt(names@[keys[j] as int].spec_bytes(),names@[*index as int].spec_bytes()));
                    }
                }
            }
            let copy = causes.clone();
            let prior_value = out.insert(label,copy);
            proof {
                assert(prior_value is None);
                assert(out@ == before.insert(key, copy));
                assert(!before.contains_key(key));
                let inserted=out@[key];
                assert(inserted.keys().to_set()==causes.keys().to_set());
                assert forall|pair: (PredecessorId, CauseSet)| out@.kv_pairs().contains(pair)
                    == before.kv_pairs().insert((key, inserted)).contains(pair) by {
                    pair_membership(out@, pair);
                    pair_membership(before, pair);
                    if pair.0 == key {
                        assert(!before.contains_key(pair.0));
                    } else if before.contains_key(pair.0) {
                        assert(before[pair.0] == out@[pair.0]);
                    }
                }
                assert(out@.kv_pairs() =~= before.kv_pairs().insert((key,inserted)));
                let added=(key.key(),inserted.keys().to_set());
                let named = |p:(PredecessorId,CauseSet)| (p.0.key(),p.1.keys().to_set());
                before.kv_pairs().lemma_set_map_insert_commute((key,inserted),named);
                assert(reached_rows(out@) =~= reached_rows(before).insert(added));
                let to_name=|p:(usize,CauseSet)| (names@[p.0 as int].spec_bytes(),p.1.keys().to_set());
                entries.take(pos).map_values(to_name).lemma_push_to_set_commute(added);
                assert(entries.take(pos+1).map_values(to_name) =~= entries.take(pos).map_values(to_name).push(added));
            }
        }
        proof {
            assert(entries.take(entries.len() as int) =~= entries);
            assert(named_entries(names@,entries) =~= named_members(names@,nodes@)) by {
                let by_name=|p:(usize,CauseSet)| (names@[p.0 as int].spec_bytes(),p.1.keys().to_set());
                assert forall |q:(Seq<u8>,Set<Seq<u8>>)| named_entries(names@,entries).contains(q) == named_members(names@,nodes@).contains(q) by {
                    if named_entries(names@,entries).contains(q) {
                        let i=choose|i:int| 0<=i<entries.len() && entries.map_values(by_name)[i]==q;
                        assert(entries.to_set().contains(entries[i]));
                    } else if named_members(names@,nodes@).contains(q) {
                        let kv=choose|kv:(usize,CauseSet)| nodes@.kv_pairs().contains(kv) && by_name(kv)==q;
                        let i=choose|i:int| 0<=i<entries.len() && entries[i]==kv;
                        assert(entries.map_values(by_name)[i]==q);
                    }
                }
            }
        }
        out
    }
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::*;
#[cfg(not(verus_keep_ghost))]
mod native {
    use serde::{Deserialize, Serialize};
    use std::collections::{BTreeMap, BTreeSet};

    pub use crate::verified_graph::{
        CauseSet, Closure, Edge, EdgeKind, Origin, Predecessor, PredecessorId, PredecessorTree,
        Seed, TraversedEdge, UnionEdge, union,
    };

    impl std::fmt::Debug for EdgeKind {
        // verus-boundary c69645e617a1db399334190c5bde33dda7536e5649bc8d18a713d4ad0af38f33 Render the graph type with Rust's Debug formatter.
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str(match self {
                Self::Compile => "Compile",
                Self::BuildInput => "BuildInput",
                Self::RuntimeInput => "RuntimeInput",
                Self::TestExecution => "TestExecution",
                Self::JudgeTrigger => "JudgeTrigger",
            })
        }
    }
    impl Serialize for EdgeKind {
        // verus-boundary 93a765f1bcad60595ee2c98ed3c982dc7d36a80cf000e65319e2ec6857628882 Write this graph type through its Serde wire representation.
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            serializer.serialize_str(self.wire_name())
        }
    }
    impl<'de> Deserialize<'de> for EdgeKind {
        // verus-boundary 7305ce90944369148ee6c234ec03cacc20a9ae6ef72782882d72498717cb4c3d Read the declared graph representation through Serde.
        fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            struct KindVisitor;
            impl serde::de::Visitor<'_> for KindVisitor {
                type Value = EdgeKind;
                // verus-boundary df80ce1adfe164ecc009dfe08d7833b017887db2551e593f3949cc96ee037262 Write the expected edge-kind description to the Serde formatter.
                fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    formatter.write_str("a canonical FILEMAP edge kind")
                }
                // verus-boundary 44c3ffce0f467e8452b664b8c7c8067b4851d4c88bb628f5dc4f0e33a986975b Map from_wire rejection to a Serde invalid-value diagnostic.
                fn visit_str<E: serde::de::Error>(self, value: &str) -> Result<EdgeKind, E> {
                    EdgeKind::from_wire(value)
                        .ok_or_else(|| E::invalid_value(serde::de::Unexpected::Str(value), &self))
                }
            }
            deserializer.deserialize_str(KindVisitor)
        }
    }
    impl std::fmt::Debug for Edge {
        // verus-boundary acd7e63108988c2af42c7c976119a906e7fda4e0095e78ea25949549c1effba2 Render the graph type with Rust's Debug formatter.
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter
                .debug_struct("Edge")
                .field("from", &self.from)
                .field("kind", &self.kind)
                .field("to", &self.to)
                .finish()
        }
    }
    #[derive(Serialize, Deserialize)]
    #[serde(remote = "Edge", rename = "Edge")]
    struct EdgeFields {
        from: String,
        kind: EdgeKind,
        to: String,
    }
    impl Serialize for Edge {
        // verus-boundary 968cdb2740725de98bc4d8813ea6074388fa30cfcfd28f988007a1a11b408568 Write this graph type through its Serde wire representation.
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            EdgeFields::serialize(self, serializer)
        }
    }
    impl<'de> Deserialize<'de> for Edge {
        // verus-boundary 631cb87bc67f7cae1788539a1a9951f761a80cc5f930feb60c84494bd1f9853b Read the declared graph representation through Serde.
        fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            EdgeFields::deserialize(deserializer)
        }
    }
    #[derive(Serialize, Deserialize)]
    #[serde(remote = "Origin", rename_all = "lowercase")]
    enum OriginFields {
        Base,
        Candidate,
        Both,
    }
    impl Serialize for Origin {
        // verus-boundary 7f91be691307136d087873f9dff68cfbead7439e375ee658ebbb51189c5c6156 Write this graph type through its Serde wire representation.
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            OriginFields::serialize(self, serializer)
        }
    }
    impl<'de> Deserialize<'de> for Origin {
        // verus-boundary 61815e90aaecc4cf709ca7a5335f3ae4bf26df4cb686ea1cb0598179c18ad745 Read the declared graph representation through Serde.
        fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            OriginFields::deserialize(deserializer)
        }
    }
    impl std::fmt::Debug for Origin {
        // verus-boundary fd4e4fbb750fa7bb3c097c861d376b0ac722d6901b513a5a3f353520e66a8e1a Render the graph type with Rust's Debug formatter.
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str(match self {
                Self::Base => "Base",
                Self::Candidate => "Candidate",
                Self::Both => "Both",
            })
        }
    }
    #[derive(Serialize, Deserialize)]
    #[serde(remote = "UnionEdge", rename = "UnionEdge")]
    struct UnionEdgeFields {
        #[serde(flatten)]
        edge: Edge,
        origin: Origin,
    }
    impl Serialize for UnionEdge {
        // verus-boundary 41b1e5c1c153d9180f08c90f7159913d7fe22d31731dde49c7b2f7056a75b626 Write this graph type through its Serde wire representation.
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            UnionEdgeFields::serialize(self, serializer)
        }
    }
    impl<'de> Deserialize<'de> for UnionEdge {
        // verus-boundary c7fa1c541da5fd781398675a6cf9c3f70c449eaf70643b8fdb11ac9b0ae51718 Read the declared graph representation through Serde.
        fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            UnionEdgeFields::deserialize(deserializer)
        }
    }
    impl std::fmt::Debug for UnionEdge {
        // verus-boundary d61879200258afcf6ca63bd0fb817d7a1c4b5d3ce0d285e993878e5081b4ac52 Render the graph type with Rust's Debug formatter.
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter
                .debug_struct("UnionEdge")
                .field("edge", &self.edge)
                .field("origin", &self.origin)
                .finish()
        }
    }
    pub(crate) struct JsonSeedId;

    impl crate::verified_graph::SeedEncoder for JsonSeedId {
        // verus-boundary c6b11111d50fe9fda94f83166ab0bdaf049ece1ca1fcbcb6875eac6e238b40eb Encode the seed identity as a JSON string.
        fn encode(&self, fields: [&str; 3]) -> String {
            serde_json::to_string(&fields).expect("three string fields serialize as a JSON array")
        }
    }

    impl std::fmt::Debug for Seed {
        // verus-boundary d835e87d8e7fc52e727082ad63e9202003e85765156853df539d5c6ae249811e Render the graph type with Rust's Debug formatter.
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter
                .debug_struct("Seed")
                .field("id", &self.id)
                .field("node", &self.node)
                .field("reference", &self.reference)
                .field("reason", &self.reason)
                .finish()
        }
    }
    #[derive(Serialize, Deserialize)]
    #[serde(remote = "Seed", rename = "Seed")]
    struct SeedFields {
        id: String,
        node: String,
        reference: String,
        reason: String,
    }
    impl Serialize for Seed {
        // verus-boundary f663c7ed2e2ae3be01f350ae29ce7c2c9db7bb75cbbacd9cd8db7cddc8668637 Write this graph type through its Serde wire representation.
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            SeedFields::serialize(self, serializer)
        }
    }
    impl<'de> Deserialize<'de> for Seed {
        // verus-boundary a4110456412154dc51b9f973a16b3664451e9836ba9e620debd589cbe02b44b7 Read the declared graph representation through Serde.
        fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            SeedFields::deserialize(deserializer)
        }
    }
    impl std::fmt::Debug for PredecessorTree {
        // verus-boundary 34b0748109db4526b0f3e8ccb0ebedbe826c0f4befbe95965f663d1f00833d81 Render the graph type with Rust's Debug formatter.
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter
                .debug_map()
                .entries(self.entries().iter().map(|row| (&row.node, &row.parent)))
                .finish()
        }
    }
    impl Serialize for PredecessorTree {
        // verus-boundary 006185e541671eca8f5f781479d9d8e3717fe891c8a786af59039399811b0d72 Write this graph type through its Serde wire representation.
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            use serde::ser::SerializeMap;
            let mut map = serializer.serialize_map(Some(self.entries().len()))?;
            for row in self.entries() {
                map.serialize_entry(&row.node, &row.parent)?;
            }
            map.end()
        }
    }
    impl<'de> Deserialize<'de> for PredecessorTree {
        // verus-boundary dea675440723438ebb10bb7bab1ae64f278886cd3b86840c27ac27cf5122393b Read the declared graph representation through Serde.
        fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let rows = BTreeMap::<String, Option<Edge>>::deserialize(deserializer)?
                .into_iter()
                .map(|(node, parent)| Predecessor { node, parent })
                .collect();
            Self::new(rows).ok_or_else(|| {
                serde::de::Error::custom("predecessor nodes must be strictly ordered")
            })
        }
    }
    impl std::fmt::Debug for CauseSet {
        // verus-boundary a69ad53a66ce68bc4ba92873ecd23a4d1cb43181ef3e0858af55db22d1036779 Render the graph type with Rust's Debug formatter.
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.debug_set().entries(self.entries()).finish()
        }
    }
    impl Serialize for CauseSet {
        // verus-boundary 5b3ab913a34f97081fab95789114b6744798a34b0ee6accca9691495c5b8d8df Write this graph type through its Serde wire representation.
        fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            self.entries().serialize(serializer)
        }
    }
    impl<'de> Deserialize<'de> for CauseSet {
        // verus-boundary fb80602001825f3bc75cd24b86ec68ca3b6ad678e422843555e8e6d1a4bacf75 Read the declared graph representation through Serde.
        fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let names = Vec::<String>::deserialize(deserializer)?;
            Ok(Self::from_names(&names))
        }
    }
    impl crate::verified_graph::ReachedNodes {
        // verus-boundary dd3d71a3adbeb41c27e5ff9c816aff919e2c2e1998e2a7a3d758c9b95eece339 Borrow a cause set from the standard BTreeMap by a str key.
        pub fn get(&self, node: &str) -> Option<&CauseSet> {
            self.entries.get(node)
        }
        // verus-boundary 951d3b667382f766034dc06cc90ce1c98da1a6d9ad85371b2ad3c6996cfb466e Query the standard BTreeMap using a borrowed str.
        pub fn contains_key(&self, node: &str) -> bool {
            self.entries.contains_key(node)
        }
        // verus-boundary 4d6469f128b1f9f8c739ea769aa35f05dd5109de7e5d1ac6ccbabf5f7cf54696 Read the standard BTreeMap emptiness flag.
        pub fn is_empty(&self) -> bool {
            self.entries.is_empty()
        }
        // verus-boundary 68db85d9b752e90234da7483396187f9b7b8938920a6110ff78377a5e4d9ceb0 Expose borrowed BTreeMap keys as an exact-size double-ended iterator.
        pub fn keys(&self) -> impl DoubleEndedIterator<Item = &String> + ExactSizeIterator {
            self.entries.keys().map(|node| &node.0)
        }
        // verus-boundary 69e08cbc91c563e320df43fadb89e9557ac1e0fa67d0608a2ceb4011dd2ef2dd Project owned BTreeMap keys without copying their storage.
        pub fn into_keys(self) -> impl DoubleEndedIterator<Item = String> + ExactSizeIterator {
            self.entries.into_keys().map(|node| node.0)
        }
    }

    impl std::ops::Index<&str> for crate::verified_graph::ReachedNodes {
        type Output = CauseSet;
        // verus-boundary 838b6f47a00527f80597d373b39ef531edd6be15236c90e311809e95bf12eccb Delegate borrowed indexing and missing-key panic to BTreeMap.
        fn index(&self, node: &str) -> &CauseSet {
            &self.entries[node]
        }
    }

    impl<'a> IntoIterator for &'a crate::verified_graph::ReachedNodes {
        type Item = (&'a String, &'a CauseSet);
        type IntoIter = std::iter::Map<
            std::collections::btree_map::Iter<'a, PredecessorId, CauseSet>,
            fn((&'a PredecessorId, &'a CauseSet)) -> Self::Item,
        >;
        // verus-boundary f91f5ccc4d7a402a5cde80716e9e91c82e1f93f996ad2a75f6cba747bd618306 Expose the ordered BTreeMap key and causes via the standard iterator trait.
        fn into_iter(self) -> Self::IntoIter {
            self.entries.iter().map(|(node, seeds)| (&node.0, seeds))
        }
    }

    impl std::borrow::Borrow<str> for PredecessorId {
        // verus-boundary e4ecaae17f9db99fbe5067a383012dc340209c88837d647c6bd43b596f37821e Expose the inner String to the standard library Borrow trait.
        fn borrow(&self) -> &str {
            &self.0
        }
    }

    /// Each ID identifies one root in the public predecessor dictionary.
    // verus-boundary dd0af055b596c9f2fd4d0f99511d8282efa0be1fc6f291c90353be979a8bf9da Format conflicting_seed_roots diagnostics or return closure_for_bound_roots.
    pub fn closure(edges: &[UnionEdge], seeds: &[Seed]) -> Result<Closure, String> {
        if let Some((first, second)) = crate::verified_graph::conflicting_seed_roots(seeds) {
            return Err(format!(
                "E_SEED_ID_CONFLICT: seed ID {:?} refers to both {:?} and {:?}",
                seeds[first].id, seeds[first].node, seeds[second].node
            ));
        }
        Ok(closure_for_bound_roots(edges, seeds))
    }

    pub(crate) use crate::verified_graph::closure_for_bound_roots;

    impl Closure {
        // verus-boundary 32d8efa779f89c84ffd5cf55553854c2b1081a274a48ce58404941232a04188e Collect selected_test_targets in the public BTreeSet representation.
        pub fn selected_tests(&self) -> BTreeSet<String> {
            BTreeSet::from_iter(crate::verified_graph::selected_test_targets(
                &self.traversed,
            ))
        }
        // verus-boundary 382402d9e85629a010ed50a975bddd6d29149e2f5ab34d14e5e786073be5e2c4 Resolve a borrowed seed key and delegate to PredecessorTree::witness.
        pub fn witness(&self, seed: &str, node: &str) -> Option<Vec<Edge>> {
            self.predecessors.get(seed)?.witness(node)
        }
    }

    /// Compute both endpoint origins and the traversed subgraph for scoped CI replay.
    // verus-boundary 8bdf92526c38209e5fcf2915b29d76c69f6e647120ad13db89024016849795cc Decode the closure query and serialize the selected_test_targets and reached graph projection.
    pub fn query_closure(input: impl std::io::Read) -> Result<serde_json::Value, String> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Input {
            base: BTreeSet<Edge>,
            candidate: BTreeSet<Edge>,
            seeds: Vec<Seed>,
            reachable_only: bool,
        }
        let request: Input = serde_json::from_reader(input).map_err(|e| e.to_string())?;
        let edges = union(&request.base, &request.candidate);
        let result = closure(&edges, &request.seeds)?;
        let selected = result.selected_tests();
        let reached: Vec<_> = result.reached.keys().collect();
        let mut response = serde_json::json!({"selected_tests":selected,"reached":reached});
        if request.reachable_only {
            let reachable: Vec<_> = edges
                .iter()
                .filter(|edge| result.reached.contains_key(&edge.edge.from))
                .collect();
            response["edges"] = serde_json::json!(reachable);
        } else {
            response["edges"] = serde_json::json!(edges);
            response["closure"] = serde_json::json!(result);
        }
        Ok(response)
    }
}
