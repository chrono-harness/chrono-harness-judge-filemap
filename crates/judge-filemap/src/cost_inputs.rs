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
    // verus-boundary 9cf9eb71ad314b0759be7d0d483e85188d6554857df2723c796251551d22115e Decode the registration reply, pass its fields to cost_reply and serialize the bound_cost_input projection.
    fn prepare_request(
        req: &Request,
        protocol: &Value,
        outputs: &mut Value,
    ) -> Result<Value, String> {
        let program = Program::resolve(
            &req.candidate.root,
            "chrono-judge-registration",
            req.observations["environment"]["effective"]["PATH"].as_str(),
        )?;
        let env = serde_json::from_value(req.observations["environment"]["effective"].clone())
            .map_err(|e| e.to_string())?;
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
        let (facts, result) =
            super::cost_reply(identity, facts, reply.get("error").map(Value::as_str));
        if let Some(facts) = facts {
            outputs["git_facts"] = facts;
        }
        result?;
        let parsed: Impact = crate::decode_impact(req.raw["impact"].clone())
            .map_err(|e| format!("E_IMPACT: {e}"))?;
        let prior = req.raw["prior_results"]
            .as_array()
            .ok_or("missing prior results")?;
        if !super::bound_cost_input(
            prior,
            &req.raw["impact"],
            crate::verified_graph::admit_delta(&req.delta, &parsed.delta).is_ok(),
        ) {
            return Err("E_IMPACT: missing or conflicting bound FILEMAP output".into());
        }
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
