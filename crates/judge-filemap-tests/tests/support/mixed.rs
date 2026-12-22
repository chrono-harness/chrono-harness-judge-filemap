//! Process replacement for the FILEMAP endpoint test's two classifier calls.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
enum Query { Documents, Classify, Invalid }

fn query(count: usize, command: &str) -> (out: Query)
    ensures out == if count != 1 { Query::Invalid }
        else if command@ == "document-paths-v1"@ { Query::Documents }
        else if command@ == "classify-v1"@ { Query::Classify }
        else { Query::Invalid },
{
    if count != 1 { Query::Invalid }
    else if command == "document-paths-v1" { Query::Documents }
    else if command == "classify-v1" { Query::Classify }
    else { Query::Invalid }
}
}

#[cfg(not(verus_keep_ghost))]
mod classification;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::io::Write;

#[cfg(not(verus_keep_ghost))]
fn run() -> Result<Value, String> {
    let wire: Value = serde_json::from_reader(std::io::stdin().lock()).unwrap();
    let delta = wire["delta"].as_array().unwrap();
    let paths: Vec<_> = delta.iter().map(|d| d["path"].as_str().unwrap()).collect();
    assert!(paths.contains(&"src.bin"));
    let plan = std::path::Path::new(".git/mixed-plan");
    let args: Vec<_> = std::env::args().skip(1).collect();
    match query(
        args.len(),
        args.first().map(String::as_str).unwrap_or_default(),
    ) {
        Query::Documents => {
            assert!(wire["base"].is_array() && wire["candidate"].is_array());
            if plan.exists() {
                std::fs::write(".git/mixed-input", serde_json::to_vec(&wire).unwrap()).unwrap();
                std::io::stdout()
                    .write_all(&std::fs::read(plan).unwrap())
                    .unwrap();
                std::io::stdout().flush().unwrap();
                std::process::exit(0);
            }
            Ok(json!({"base":[],"candidate":[]}))
        }
        Query::Classify => {
            assert_eq!(wire["base"]["surfaces"]["src.bin"], "product");
            assert!(wire["candidate"]["workflow"].is_string());
            if plan.exists() {
                std::fs::write(".git/mixed-classify", serde_json::to_vec(&wire).unwrap()).unwrap();
                if let Ok(bytes) = std::fs::read(".git/mixed-reply") {
                    std::io::stdout().write_all(&bytes).unwrap();
                    std::io::stdout().flush().unwrap();
                    std::process::exit(0);
                }
                return classification::reply(&paths);
            }
            assert_eq!(wire["before"], json!({}));
            assert_eq!(wire["after"], json!({}));
            std::fs::write(
                ".git/classifier-delta.json",
                serde_json::to_vec(delta).unwrap(),
            )
            .unwrap();
            classification::reply(&paths)
        }
        Query::Invalid => panic!("unexpected mixed command"),
    }
}
#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    match run() {
        Ok(v) => {
            let mut out = std::io::stdout().lock();
            serde_json::to_writer(&mut out, &v).unwrap();
            out.flush().unwrap();
            0.into()
        }
        Err(e) => {
            eprintln!("{e}");
            2.into()
        }
    }
}
