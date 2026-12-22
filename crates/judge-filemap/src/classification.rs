//! Read only named semantic documents for the installed mixed-change classifier.
#![allow(unexpected_cfgs)]

pub mod policy {
    use vstd::prelude::*;
    verus! {
    #[derive(Clone, Copy)]
    pub enum Side { Base, Candidate }
    pub enum Source { Invalid, Config, Judges, Projects, Filemap, Workflow, Read(&'static str) }

    pub fn changed_surface<T>(changed: bool, value: T) -> (out: Option<T>)
        ensures out == if changed { Some(value) } else { None },
    {
        if changed { Some(value) } else { None }
    }

    /// A second declaration must never replace the first surface for this path.
    pub(crate) fn record_surface<K: Ord + Copy, T>(
        surfaces: &mut std::collections::BTreeMap<K, T>, key: K, changed: bool, value: T,
    )
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<K>(),
            vstd::std_specs::btree::btree_map_inv(old(surfaces)),
        ensures vstd::std_specs::btree::btree_map_inv(final(surfaces)),
            final(surfaces)@ == if changed && !old(surfaces)@.contains_key(key) {
                old(surfaces)@.insert(key, value)
            } else { old(surfaces)@ },
    {
        broadcast use vstd::std_specs::btree::group_btree_axioms;
        if let Some(surface) = changed_surface(changed, value) {
            if !surfaces.contains_key(&key) { surfaces.insert(key, surface); }
        }
    }

    pub(crate) enum Document<'a, T> { Registered(&'a T), Blob(T) }

    /// Only an external source requires a Git read. Keep the selected role
    /// and the endpoint of that read bound to the source decision.
    pub(crate) fn load_document<'a, T, E, I: FnOnce() -> E, F: FnOnce(&'static str) -> Result<T, E>>(
        source: Source, docs: [&'a T; 5], invalid: I, read: F,
    ) -> (out: Result<Document<'a, T>, E>)
        requires source is Invalid ==> invalid.requires(()),
            source matches Source::Read(side) ==> read.requires((side,)),
        ensures match source {
            Source::Invalid => out matches Err(e) && invalid.ensures((), e),
            Source::Config => out == Ok(Document::Registered(docs[0])),
            Source::Judges => out == Ok(Document::Registered(docs[1])),
            Source::Projects => out == Ok(Document::Registered(docs[2])),
            Source::Filemap => out == Ok(Document::Registered(docs[3])),
            Source::Workflow => out == Ok(Document::Registered(docs[4])),
            Source::Read(side) => match out {
                Ok(Document::Blob(v)) => read.ensures((side,), Ok(v)),
                Err(e) => read.ensures((side,), Err(e)),
                _ => false,
            },
        },
    {
        Ok(match source {
            Source::Invalid => return Err(invalid()),
            Source::Config => Document::Registered(docs[0]),
            Source::Judges => Document::Registered(docs[1]),
            Source::Projects => Document::Registered(docs[2]),
            Source::Filemap => Document::Registered(docs[3]),
            Source::Workflow => Document::Registered(docs[4]),
            Source::Read(side) => Document::Blob(read(side)?),
        })
    }

    /// Input errors stop classification. A classifier error is instead
    /// delivered to the impact producer as a finding.
    pub(crate) fn classify_pair<T, V, E, F: FnOnce(T, T) -> Result<V, E>>(
        pair: Result<(T, T), E>, classify: F,
    ) -> (out: Result<Result<V, E>, E>)
        requires pair matches Ok((a, b)) ==> classify.requires((a, b)),
        ensures match pair {
            Err(e) => out == Err(e),
            Ok((a,b)) => out matches Ok(reply) && classify.ensures((a,b), reply),
        },
    {
        let (a, b) = pair?;
        Ok(classify(a, b))
    }

    pub fn named_document(pointers: usize) -> (named: bool)
        ensures named == (pointers > 0),
    {
        pointers != 0
    }

    /// Both maps share a mutable reader. A failed base read must stop the sequence.
    pub fn read_pair<T, E, F: FnOnce() -> Result<T, E>>(
        before: Result<T, E>, candidate: F,
    ) -> (out: Result<(T, T), E>)
        requires before.is_ok() ==> candidate.requires(()),
        ensures match before {
            Err(e) => out == Err(e),
            Ok(base) => match out {
                Ok((a, b)) => a == base && candidate.ensures((), Ok(b)),
                Err(e) => candidate.ensures((), Err(e)),
            },
        },
    {
        let base = before?;
        let after = candidate()?;
        Ok((base, after))
    }

    /// Only a named path with a blob at this endpoint can supply a document.
    pub fn path_available(side: Side, named: bool, old_blob: bool, new_blob: bool) -> (ok: bool)
        ensures ok == (named && match side { Side::Base => old_blob, Side::Candidate => new_blob }),
    {
        named && match side { Side::Base => old_blob, Side::Candidate => new_blob }
    }

    /// A registration document is already decoded for this endpoint. Later
    /// registry roles retain the original precedence when they share a path.
    pub fn select_source(side: Side, present: bool, repeated: bool, config: bool,
        judges: bool, projects: bool, filemap: bool, workflow: bool) -> (source: Source)
        ensures match source {
            Source::Invalid => !present || repeated,
            Source::Workflow => present && !repeated && workflow,
            Source::Filemap => present && !repeated && !workflow && filemap,
            Source::Projects => present && !repeated && !workflow && !filemap && projects,
            Source::Judges => present && !repeated && !workflow && !filemap && !projects && judges,
            Source::Config => present && !repeated && !workflow && !filemap && !projects && !judges && config,
            Source::Read(endpoint) => present && !repeated && !workflow && !filemap && !projects && !judges && !config
                && endpoint@ == match side { Side::Base => "base"@, Side::Candidate => "candidate"@ },
        },
    {
        if !present || repeated { Source::Invalid }
        else if workflow { Source::Workflow }
        else if filemap { Source::Filemap }
        else if projects { Source::Projects }
        else if judges { Source::Judges }
        else if config { Source::Config }
        else { Source::Read(match side { Side::Base => "base", Side::Candidate => "candidate" }) }
    }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::for_endpoints;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::policy::{
        Document, Side, classify_pair, load_document, named_document, path_available, read_pair,
        record_surface, select_source,
    };
    use crate::registration::Endpoint;
    use crate::{
        Delta,
        runtime::{Program, Reader},
    };
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        path::Path,
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Paths {
        base: Vec<String>,
        candidate: Vec<String>,
    }

    // verus-boundary e65d314ff74a547be7d15fd58ac4835628ba094fda7d9b0b5abe64d10697dc26 Serialize the first changed declaration selected by record_surface for each path.
    fn endpoint(r: &Endpoint, delta: &BTreeSet<&str>) -> Value {
        let mut surfaces = BTreeMap::new();
        for file in r.filemap()["files"].as_array().unwrap() {
            let path = file["path"].as_str().unwrap();
            record_surface(&mut surfaces, path, delta.contains(path), &file["surface"]);
        }
        json!({"surfaces":surfaces,"workflow":r.config()["registries"]["workflow"],"semantic_fields":r.config()["semantic_fields"]})
    }

    // Registration resolves selectors and historical conversions before classification.
    // External documents must be read with this invocation's Git reader.
    // verus-boundary bc462eac56fd1071a3dd630b493b39ffe08d0be20d2590fa35ad5652fb3c8ec8 Borrow registered documents and read requested Git blobs through select_source and load_document.
    fn documents(
        side: Side,
        registration: &Endpoint,
        paths: &[String],
        present: &BTreeSet<&str>,
        reader: &mut Reader,
    ) -> Result<BTreeMap<String, Value>, String> {
        let mut docs = BTreeMap::new();
        for path in paths {
            let registries = &registration.config()["registries"];
            let source = select_source(
                side,
                present.contains(path.as_str()),
                docs.contains_key(path),
                registration.effective_config_path() == path,
                registries["judges"] == *path,
                registries["projects"] == *path,
                registries["filemap"] == *path,
                registries["workflow"] == *path,
            );
            let doc = match load_document(
                source,
                [
                    registration.config(),
                    registration.judges(),
                    registration.projects(),
                    registration.filemap(),
                    registration.workflow(),
                ],
                || format!("invalid document-paths-v1 reply for {path}"),
                |endpoint| reader.document(endpoint, path),
            )? {
                Document::Registered(value) => value.clone(),
                Document::Blob(value) => value,
            };
            docs.insert(path.clone(), doc);
        }
        Ok(docs)
    }

    // verus-boundary ce80ca672460eeb794e66c4f7ce0800f967bcd311d4d3d931fda2ca60dbbe5c5 Adapt the Mixed command and JSON documents to read_pair and classify_pair.
    pub(crate) fn for_endpoints(
        root: &Path,
        endpoints: [&Endpoint; 2],
        delta: &[Delta],
        reader: &mut Reader,
        search_path: Option<&str>,
    ) -> Result<Result<Value, String>, String> {
        let [base, candidate] = endpoints;
        let program = Program::resolve(root, "chrono-judge-mixed", search_path)?;
        let invoke = |operation: &str, request: Value| -> Result<Value, String> {
            let input = serde_json::to_vec(&request).map_err(|e| e.to_string())?;
            let output = program.run(
                root,
                operation,
                &BTreeMap::new(),
                &candidate.config()["protocol"],
                &input,
            )?;
            crate::strict_json::parse(&output)
        };
        let plan = json!({
            "base": base.config()["semantic_fields"],
            "candidate": candidate.config()["semantic_fields"],
            "delta": delta,
        });
        let selected: Paths = serde_json::from_value(invoke("document-paths-v1", plan)?)
            .map_err(|e| format!("invalid document paths: {e}"))?;
        let named: BTreeSet<_> = [base, candidate]
            .iter()
            .flat_map(|endpoint| endpoint.config()["semantic_fields"].as_array().unwrap())
            .filter(|rule| named_document(rule["pointers"].as_array().unwrap().len()))
            .map(|rule| rule["path"].as_str().unwrap())
            .collect();
        let read = |side, registration, requested, reader: &mut Reader| {
            let available = delta
                .iter()
                .filter(|d| {
                    path_available(
                        side,
                        named.contains(d.path.as_str()),
                        d.old_blob.is_some(),
                        d.new_blob.is_some(),
                    )
                })
                .map(|d| d.path.as_str())
                .collect();
            documents(side, registration, requested, &available, reader)
        };
        let pair = read_pair(read(Side::Base, base, &selected.base, reader), || {
            read(Side::Candidate, candidate, &selected.candidate, reader)
        });
        classify_pair(pair, |before, after| {
            let paths = delta.iter().map(|d| d.path.as_str()).collect();
            invoke(
                "classify-v1",
                json!({"base":endpoint(base,&paths),"candidate":endpoint(candidate,&paths),"delta":delta,"before":before,"after":after}),
            )
        })
    }
}
