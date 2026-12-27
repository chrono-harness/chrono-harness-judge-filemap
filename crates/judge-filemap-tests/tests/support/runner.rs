//! Emulate the installed runner at its command boundary. Git and both data commands are test executables.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Leave the discovery observation usable so the caller reaches its final observation.
pub fn refuse_final_observation(ordinal: usize, inject: bool) -> (refused: bool)
    ensures refused == (ordinal == 2 && inject),
{
    ordinal == 2 && inject
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    io::{self, BufRead, Read, Write},
    process::{Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
fn git(args: &[&str]) -> Result<Vec<u8>, String> {
    let out = Command::new(env!("CHRONO_TEST_GIT"))
        .arg("-C")
        .arg(".")
        .args(args)
        .output()
        .unwrap();
    if out.status.success() {
        Ok(out.stdout)
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into())
    }
}
#[cfg(not(verus_keep_ghost))]
fn tree(commit: &str) -> Result<BTreeMap<String, (String, String)>, String> {
    let bytes = git(&["ls-tree", "-rz", "--full-tree", commit])?;
    let mut map = BTreeMap::new();
    for record in bytes.split(|b| *b == 0).filter(|r| !r.is_empty()) {
        let (description, path) = std::str::from_utf8(record)
            .unwrap()
            .split_once('\t')
            .unwrap();
        let mut fields = description.split_whitespace();
        let mode = fields.next().unwrap();
        fields.next();
        let blob = fields.next().unwrap();
        map.insert(path.to_owned(), (mode.to_owned(), blob.to_owned()));
    }
    Ok(map)
}
#[cfg(not(verus_keep_ghost))]
fn operation(header: &Value, q: &Value) -> Result<Value, String> {
    let which = q["endpoint"].as_str().unwrap_or("base");
    let oid = header[which].as_str().unwrap();
    match q["op"].as_str().unwrap() {
        "json-blob" => {
            let path = q["path"].as_str().unwrap();
            serde_json::from_slice(&git(&["show", &format!("{oid}:{path}")])?)
                .map_err(|e| e.to_string())
        }
        "verify-tree" => Ok(json!(
            String::from_utf8(git(&["rev-parse", &format!("{oid}^{{tree}}")])?)
                .unwrap()
                .trim()
        )),
        "registry-snapshot" => {
            let ep: Value =
                serde_json::from_str(include_str!("../fixtures/registration-standard.json"))
                    .unwrap();
            let mut values = BTreeMap::new();
            let mut originals = BTreeMap::new();
            for role in ["config", "filemap", "projects", "judges", "workflow"] {
                let path = ep["original_schemas"][role][0].as_str().unwrap();
                let text = String::from_utf8(git(&["show", &format!("{oid}:{path}")])?).unwrap();
                values.insert(path, serde_json::from_str::<Value>(&text).unwrap());
                let mut text = text;
                if role == "filemap" && std::fs::exists(".git/large-originals").unwrap() {
                    // The source bytes change, but the decoded endpoint is identical.
                    text.extend(std::iter::repeat_n(' ', 32 * 1024 * 1024));
                }
                originals.insert(path, text);
            }
            Ok(
                json!({"originals":originals,"values":values,"effective_path":header["config"],"selection":null}),
            )
        }
        "delta" => {
            let a = tree(header["base"].as_str().unwrap())?;
            let b = tree(header["candidate"].as_str().unwrap())?;
            let mut changes = vec![];
            for path in a
                .keys()
                .chain(b.keys())
                .collect::<std::collections::BTreeSet<_>>()
            {
                let (old, new) = (a.get(path), b.get(path));
                if old == new {
                    continue;
                }
                changes.push(json!({"kind":if old.is_none(){"A"}else if new.is_none(){"D"}else{"M"},"path":path,
                    "old_blob":old.map(|v|&v.1),"new_blob":new.map(|v|&v.1),"old_mode":old.map(|v|&v.0),"new_mode":new.map(|v|&v.0)}));
            }
            Ok(json!(changes))
        }
        "observation" => Ok(Value::Null),
        op => panic!("unexpected fixture operation {op}"),
    }
}
#[cfg(not(verus_keep_ghost))]
fn main() {
    if std::env::args_os().nth(1).as_deref() == Some(std::ffi::OsStr::new("judge-command-v1")) {
        let args: Vec<_> = std::env::args_os().skip(2).collect();
        assert_eq!(args[0], "chrono-judge-filemap");
        assert_eq!(args[1], std::env::var_os("EXPECTED_VERSION").unwrap());
        assert_eq!(args[2], std::env::var_os("EXPECTED_FILEMAP").unwrap());
        assert_eq!(args[3], "evaluate-data-v1");
        assert_eq!(args[4], "E_INPUT");
        let mut out = io::stdout().lock();
        for arg in &args[5..] {
            out.write_all(arg.as_encoded_bytes()).unwrap();
            out.write_all(&[0]).unwrap();
        }
        io::copy(&mut io::stdin().lock(), &mut out).unwrap();
        out.flush().unwrap();
        eprintln!("judge rejected");
        std::process::exit(9);
    }
    if std::env::args().nth(1).as_deref() == Some("prepare-command-v1") {
        use std::os::unix::process::CommandExt;
        // The test supplies the already prepared envelope on stdin.
        let args: Vec<_> = std::env::args_os().skip(2).collect();
        assert_eq!(args.len(), 2);
        assert_eq!(args[0], std::env::var_os("EXPECTED_FILEMAP").unwrap());
        assert_eq!(args[1], "cost-data-v1");
        let error = Command::new(&args[0]).arg(&args[1]).exec();
        panic!("cost query failed: {error}");
    }
    assert!(std::env::var_os(chrono_bulk::ENV).is_none());
    let mut input = io::stdin().lock();
    let mut first = String::new();
    input.read_line(&mut first).unwrap();
    let header: Value = serde_json::from_str(&first).unwrap();
    match std::env::args().nth(1).unwrap().as_str() {
        "git-facts-v1" => {
            let header = match header["mode"].as_str().unwrap() {
                "config" => header,
                "request" => {
                    let req = &header["request"];
                    json!({"base":req["base"]["commit"],"candidate":req["candidate"]["commit"],"config":req["config_path"]})
                }
                mode => panic!("unexpected reader mode {mode}"),
            };
            if ["base", "candidate"]
                .iter()
                .any(|end| !header[*end].as_str().is_some_and(|s| s.len() == 40))
            {
                println!("{}", json!({"Err":"invalid endpoint object ID"}));
                return;
            }
            let faults = std::fs::read_to_string(".git/reader-faults").unwrap_or_default();
            println!("{}", json!({"Ok":{"bound":faults.starts_with("bound-")}}));
            io::stdout().flush().unwrap();
            let mut observations = 0;
            for line in input.lines() {
                let q: Value = serde_json::from_str(&line.unwrap()).unwrap();
                if faults.contains("record") {
                    let mut log = std::fs::OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open(".git/reader-log")
                        .unwrap();
                    writeln!(log, "{q}").unwrap();
                }
                if q["op"] == "json-blob" && faults.contains("truncate") {
                    print!("{{");
                    io::stdout().flush().unwrap();
                    return;
                }
                let response = if q["op"] == "observation" {
                    observations += 1;
                    if refuse_final_observation(observations, faults.contains("observation")) {
                        Err("observation failed".to_owned())
                    } else if faults == "bound-invalid" {
                        Ok(json!({"environment":{"inherited":{"PATH":false}}}))
                    } else if faults == "bound-path" {
                        Ok(
                            json!({"environment":{"inherited":{"PATH":"observed","KEEP":"yes","DROP":null}},"processes":[]}),
                        )
                    } else if faults.contains("trace") {
                        let local = if observations == 1 {
                            json!(["before"])
                        } else {
                            json!(["before", "after"])
                        };
                        let facts = json!({"binding":"same","processes":local});
                        Ok(match (observations, faults.as_str()) {
                            (2, "trace-unbound") => Value::Null,
                            (2, "trace-absent") => json!({"binding":"same"}),
                            (2, "trace-invalid") => json!({"binding":"same","processes":false}),
                            (2, "trace-short") => json!({"binding":"same","processes":[]}),
                            _ => facts,
                        })
                    } else if faults.contains("facts") {
                        Ok(json!({"processes":[{"observations": observations}]}))
                    } else {
                        Ok(Value::Null)
                    }
                } else if q["op"] == "json-blob" && faults.contains("blob-error") {
                    Err(format!(
                        "blob rejected at {}",
                        q["endpoint"].as_str().unwrap()
                    ))
                } else if q["op"] == "registry-snapshot" && faults.contains("snapshot") {
                    Err(format!(
                        "snapshot rejected at {}",
                        q["endpoint"].as_str().unwrap()
                    ))
                } else {
                    operation(&header, &q)
                };
                println!("{}", serde_json::to_string(&response).unwrap());
                io::stdout().flush().unwrap();
            }
            if faults.contains("record") {
                std::fs::write(".git/reader-closed", b"eof").unwrap();
            }
            if faults.contains("close") {
                std::process::exit(9);
            }
        }
        "run-command-v1" => {
            let path = std::path::Path::new(header["program"].as_str().unwrap());
            let name = path.file_name().unwrap().to_str().unwrap();
            let operation = header["args"][0].as_str().unwrap();
            let mut business = header["env"].clone();
            let raw = business
                .as_object_mut()
                .unwrap()
                .remove(chrono_bulk::ENV)
                .unwrap();
            let receiver = chrono_bulk::Receiver::parse(
                operation,
                raw.as_str().unwrap(),
                268_435_456,
                268_435_456,
            )
            .unwrap();
            if header["args"][0] == "impact-views-v1"
                && std::fs::read_to_string(".git/reader-faults")
                    .as_deref()
                    .ok()
                    == Some("bound-path")
            {
                assert_eq!(
                    business,
                    json!({"PATH":"observed","KEEP":"yes","CHRONO_IMPACT_VIEWS_GZIP":"1"})
                );
            }
            if header["args"][0] == "filemap-views" {
                assert_eq!(header["args"], json!(["filemap-views"]));
                assert_eq!(name, "chrono-judge-registration");
                std::fs::write("selected-program", path.as_os_str().as_encoded_bytes()).unwrap();
                assert_eq!(header["timeout_seconds"], 30);
                assert_eq!(header["output_limit_bytes"], 100000);
                let request: Value =
                    serde_json::from_slice(&std::fs::read("cost-request").unwrap()).unwrap();
                assert_eq!(
                    business,
                    request["observations"]["environment"]["effective"]
                );
                if std::path::Path::new("reject-command").exists() {
                    eprintln!("delegation rejected");
                    std::process::exit(9);
                }
                if let Ok(frame) = std::fs::read("command-frame") {
                    io::copy(&mut input, &mut io::sink()).unwrap();
                    io::stdout().write_all(&frame).unwrap();
                    return;
                }
            }
            if name == "chrono-judge-mixed" {
                assert_eq!(business, json!({}));
                assert_eq!(header["timeout_seconds"], 30);
                assert_eq!(header["output_limit_bytes"], 8388608);
            }
            assert!(matches!(
                name,
                "chrono-judge-registration" | "chrono-judge-mixed"
            ));
            assert!(
                header["expected_sha256"]
                    .as_str()
                    .is_some_and(|s| s.len() == 64)
            );
            assert!(
                header["timeout_seconds"].as_u64().unwrap() > 0
                    && header["output_limit_bytes"].as_u64().unwrap() > 0
            );
            let mut wire = Vec::new();
            input.read_to_end(&mut wire).unwrap();
            assert!(wire.len() <= 67_108_864);
            let body = receiver.read(wire.as_slice()).unwrap();
            let mut child = Command::new(path)
                .arg(header["args"][0].as_str().unwrap())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(&body).unwrap();
            let out = child.wait_with_output().unwrap();
            let mut data = out.stdout;
            let transmitted = if out.status.success() {
                let scenario = std::fs::read_to_string(".git/bulk-case").unwrap_or_default();
                let measure = operation == "impact-views-v1" && !scenario.is_empty();
                if measure && scenario != "small" {
                    let extra = usize::from(scenario != "exact");
                    data.resize(8 * 1024 * 1024 + extra, b' ');
                }
                let mut transmitted = Vec::new();
                receiver.write(&mut transmitted, &data).unwrap();
                if measure {
                    let offer: Value = serde_json::from_str(raw.as_str().unwrap()).unwrap();
                    let dir = std::path::Path::new(offer["directory"].as_str().unwrap());
                    let path = dir.join("response");
                    let request: Value = serde_json::from_slice(&body).unwrap();
                    let mut log = std::fs::OpenOptions::new()
                        .append(true)
                        .create(true)
                        .open(".git/bulk.log")
                        .unwrap();
                    let files = std::fs::read_dir(dir)
                        .unwrap()
                        .map(|f| f.unwrap().metadata().unwrap().len())
                        .sum::<u64>();
                    writeln!(
                        log,
                        "{}",
                        json!({"mode": request["operation"]["mode"],"directory":dir,
                        "request":body.len(),"stdin":wire.len(),"response":data.len(),
                        "stdout":transmitted.len(),"files":files})
                    )
                    .unwrap();
                    match scenario.as_str() {
                        "missing" => std::fs::remove_file(path).unwrap(),
                        "short" => std::fs::write(path, b"{}").unwrap(),
                        "replaced" => {
                            std::fs::rename(&path, dir.join("previous")).unwrap();
                            std::fs::copy(dir.join("previous"), path).unwrap();
                        }
                        "failed" => {
                            eprint!("command failed after writing");
                            std::process::exit(9);
                        }
                        _ => {}
                    }
                }
                transmitted
            } else {
                data
            };
            assert!(transmitted.len() as u64 <= header["output_limit_bytes"].as_u64().unwrap());
            let mut stdout = io::stdout().lock();
            writeln!(stdout,"{}",json!({"exit_code":out.status.code(),"stdout_length":transmitted.len(),"stderr_length":out.stderr.len()})).unwrap();
            stdout.write_all(&transmitted).unwrap();
            stdout.write_all(&out.stderr).unwrap();
        }
        op => panic!("unexpected runner command {op}"),
    }
}
