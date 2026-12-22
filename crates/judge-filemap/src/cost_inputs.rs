//! Prepare the FILEMAP input and ordered registration projections for the cost reporter.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
/// A matching reply retains its Git observations even when its provider failed.
pub fn cost_reply<'a, T>(identity: bool, facts: Option<T>, error: Option<Option<&'a str>>)
    -> (out: (Option<T>, Result<(), &'a str>))
    ensures
        out.0 == if identity { facts } else { None },
        out.1 == if !identity { Err("E_PROTOCOL: registration query identity") }
            else { match error {
                None => Ok(()),
                Some(Some(message)) => Err(message),
                Some(None) => Err("invalid registration error"),
            } },
{
    if !identity {
        return (None, Err("E_PROTOCOL: registration query identity"));
    }
    let result = match error {
        Some(message) => Err(message.unwrap_or("invalid registration error")),
        None => Ok(()),
    };
    (facts, result)
}

/// Write only admitted observations, including on provider failure. Never decode
/// the cost input after a failed reply.
pub(crate) fn finish_reply<T, I, W: FnOnce(T), F: FnOnce() -> Result<I, String>>(
    reply: (Option<T>, Result<(), &str>), write: W, project: F,
) -> (out: Result<I, String>)
    requires
        reply.0 matches Some(facts) ==> write.requires((facts,)),
        reply.1 is Ok ==> project.requires(()),
    ensures
        reply.0 matches Some(facts) ==> write.ensures((facts,), ()),
        match reply.1 {
            Err(message) => out matches Err(e) && e@ == message@,
            Ok(()) => project.ensures((), out),
        },
{
    if let Some(facts) = reply.0 { write(facts); }
    match reply.1 {
        Err(message) => Err(message.to_owned()),
        Ok(()) => project(),
    }
}

/// The JSON adapter observes an optional prior impact and compares it with the full value.
pub trait PriorImpact: Sized {
    spec fn comparison(&self, expected: &Self) -> Option<bool>;

    fn compare_impact(&self, expected: &Self) -> (result: Option<bool>)
        ensures result == self.comparison(expected);
}

pub fn bound_cost_input<R: PriorImpact>(rows: &[R], expected: &R, delta_matches: bool) -> (accepted: bool)
    ensures accepted == (delta_matches
        && (exists|i: int| 0 <= i < rows.len() && (#[trigger] rows@[i].comparison(expected)) == Some(true))
        && (forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows@[i].comparison(expected)) != Some(false))),
{
    delta_matches && prior_impacts_match(rows, expected)
}

/// A malformed impact takes precedence over a missing producer list. Only
/// a decoded impact with a producer list can be compared to the sealed DELTA.
pub(crate) fn bind_impact<I, R: PriorImpact, D: FnOnce(&I) -> bool>(
    decoded: Result<I, String>, prior: Option<&[R]>, expected: &R, delta_matches: D,
) -> (out: Result<I, String>)
    requires
        decoded is Ok && prior is Some ==> delta_matches.requires((&decoded.unwrap(),)),
    ensures match decoded {
        Err(message) => out == Err(message),
        Ok(impact) => match prior {
            None => out matches Err(e) && e@ == "missing prior results"@,
            Some(rows) => exists|same: bool| #[trigger] delta_matches.ensures((&impact,), same)
                && if same
                    && (exists|i: int| 0 <= i < rows.len() && (#[trigger] rows@[i].comparison(expected)) == Some(true))
                    && (forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows@[i].comparison(expected)) != Some(false))
                { out == Ok(impact) }
                else { out matches Err(e) && e@ == "E_IMPACT: missing or conflicting bound FILEMAP output"@ },
        },
    },
{
    let impact = decoded?;
    let Some(rows) = prior else { return Err("missing prior results".to_owned()); };
    let same = delta_matches(&impact);
    if bound_cost_input(rows, expected, same) {
        Ok(impact)
    } else {
        Err("E_IMPACT: missing or conflicting bound FILEMAP output".to_owned())
    }
}

/// At least one producer must supply the expected impact. Any conflicting producer rejects it.
pub fn prior_impacts_match<R: PriorImpact>(rows: &[R], expected: &R) -> (accepted: bool)
    ensures accepted == (
        (exists|i: int| 0 <= i < rows.len() && (#[trigger] rows@[i].comparison(expected)) == Some(true))
        && (forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows@[i].comparison(expected)) != Some(false))),
{
    let mut found = false;
    let mut i = 0usize;
    while i < rows.len()
        invariant
            i <= rows.len(),
            found == (exists|j: int| 0 <= j < i && (#[trigger] rows@[j].comparison(expected)) == Some(true)),
            forall|j: int| 0 <= j < i ==> (#[trigger] rows@[j].comparison(expected)) != Some(false),
        decreases rows.len() - i,
    {
        match rows[i].compare_impact(expected) {
            Some(false) => return false,
            Some(true) => found = true,
            None => {},
        }
        i += 1;
    }
    found
}
}

#[cfg(not(verus_keep_ghost))]
pub use native::prepare;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::Impact;
    use crate::{request::Request, runtime::Program};
    use serde_json::{Value, json};
    use std::io::Read;

    // verus-boundary bcafa9bb2d66ae41d4181f3df8e1b27afe47821a3a7ff19f3c04fd077c7a68b0 Deserialize and encode the cost query and its original request identifier.
    pub fn prepare(input: impl Read) -> Result<Value, String> {
        let envelope: Value = serde_json::from_reader(input).map_err(|e| e.to_string())?;
        let req = Request::new(envelope["request"].clone())?;
        let mut outputs = json!({});
        let result = prepare_request(&req, &envelope["protocol"], &mut outputs);
        Ok(json!({"request_id":req.request_id,"outputs":outputs,"result":result}))
    }
    // verus-boundary a6ab95beeac6825acb0e18a9e4b4c16fb027c07debdce1a05cc4f5b0ccf3b461 Resolve the program before decoding the JSON environment via read_pair. Adapt the command and cost_reply, finish_reply and bind_impact results.
    fn prepare_request(
        req: &Request,
        protocol: &Value,
        outputs: &mut Value,
    ) -> Result<Value, String> {
        let effective = &req.observations["environment"]["effective"];
        let (program, env) = crate::classification::policy::read_pair(
            Program::resolve(
                &req.candidate.root,
                "chrono-judge-registration",
                effective["PATH"].as_str(),
            ),
            || serde_json::from_value(effective.clone()).map_err(|e| e.to_string()),
        )?;
        let original = serde_json::to_vec(&req.raw).map_err(|e| e.to_string())?;
        let bytes = program.run(
            &req.candidate.root,
            "filemap-views",
            &env,
            protocol,
            &original,
        )?;
        let mut reply = crate::strict_json::parse(&bytes)
            .map_err(|e| format!("invalid registration filemap views: {e}"))?;
        let identity = crate::request::request_id_matches(
            Some(&req.request_id),
            reply.get("request_id").map(Value::as_str),
        );
        let facts = reply
            .as_object_mut()
            .and_then(|obj| obj.remove("git_facts"));
        let admitted = super::cost_reply(identity, facts, reply.get("error").map(Value::as_str));
        let parsed: Impact = super::finish_reply(
            admitted,
            |facts| outputs["git_facts"] = facts,
            || {
                let impact = &req.raw["impact"];
                super::bind_impact(
                    crate::decode_impact(impact.clone()).map_err(|e| format!("E_IMPACT: {e}")),
                    req.raw["prior_results"].as_array().map(Vec::as_slice),
                    impact,
                    |parsed| crate::verified_graph::admit_delta(&req.delta, &parsed.delta).is_ok(),
                )
            },
        )?;
        let impact = crate::summarize(parsed);
        Ok(
            json!({"base":reply["base"],"candidate":reply["candidate"],"impact":impact,"binding":{
                "base":req.base.commit,"candidate":req.candidate.commit,"candidate_tree":req.candidate.tree,
                "registry_digest":req.raw["registries"]["digest"],"context_digest":req.raw["context"]["sha256"]
            }}),
        )
    }

    impl super::PriorImpact for Value {
        // verus-boundary 8dd569ed71cd92e2f1c0ac6673e1fb7985104dbca7447b81c11667ddd9dad65e Observe optional impact equality in Serde JSON.
        fn compare_impact(&self, expected: &Self) -> Option<bool> {
            self["outputs"]
                .get("impact")
                .map(|impact| impact == expected)
        }
    }
}
