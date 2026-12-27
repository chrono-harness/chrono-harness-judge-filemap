#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::equal_text;
#[cfg(not(verus_keep_ghost))]
use chrono_judge_filemap::verified_graph::equal_text;

verus! {
pub enum Operation { Version, CostData, Evaluate, Summary, Endpoint, Closure, Collection, NativeImpact, Prepare, Judge }

pub fn query_usage(op: &Operation, argc: usize) -> (invalid: bool)
    ensures invalid == (argc != 1 && !(*op is Judge || *op is Version)),
{
    argc != 1 && !matches!(op, Operation::Judge | Operation::Version)
}

fn write_query<T, E, W: FnOnce(T) -> Result<(), E>>(query: Result<T, E>, write: W)
    -> (out: Result<(), E>)
    requires query matches Ok(value) ==> write.requires((value,)),
    ensures match query {
        Err(e) => out == Err(e),
        Ok(value) => write.ensures((value,), out),
    },
{
    write(query?)
}

pub fn finish<E,F: FnOnce(E)>(result: Result<(),E>, report: F) -> (status: u8)
    requires result is Err ==> report.requires((result.unwrap_err(),)),
    ensures status == if result is Ok { 0u8 } else { 2u8 },
{
    match result { Ok(()) => 0, Err(e) => { report(e); 2 } }
}

/// Unknown and non-UTF-8 words are passed to the public judge. Version accepts a sole argument.
pub fn operation(first: Option<&str>, argc: usize) -> (op: Operation)
    ensures op == match first {
        None => Operation::Judge,
        Some(name) => if argc == 1 && name@ == "--version"@ { Operation::Version } else if name@ == "cost-data-v1"@ { Operation::CostData } else if name@ == "evaluate-data-v1"@ { Operation::Evaluate } else if name@ == "impact-summary"@ { Operation::Summary } else if name@ == "endpoint-tests"@ { Operation::Endpoint } else if name@ == "closure-v1"@ { Operation::Closure } else if name@ == "collection-tests-v1"@ { Operation::Collection } else if name@ == "native-impact-v1"@ { Operation::NativeImpact } else if name@ == "cost-inputs-v1"@ { Operation::Prepare } else { Operation::Judge },
    },
{
    let name = match first { Some(name) => name, None => return Operation::Judge };
    if argc == 1 && equal_text(name, "--version") { Operation::Version }
    else if equal_text(name, "cost-data-v1") { Operation::CostData }
    else if equal_text(name, "evaluate-data-v1") { Operation::Evaluate }
    else if equal_text(name, "impact-summary") { Operation::Summary }
    else if equal_text(name, "endpoint-tests") { Operation::Endpoint }
    else if equal_text(name, "closure-v1") { Operation::Closure }
    else if equal_text(name, "collection-tests-v1") { Operation::Collection }
    else if equal_text(name, "native-impact-v1") { Operation::NativeImpact }
    else if equal_text(name, "cost-inputs-v1") { Operation::Prepare }
    else { Operation::Judge }
}
}

#[cfg(not(verus_keep_ghost))]
use std::io::Write;

#[cfg(not(verus_keep_ghost))]
// verus-boundary d56a5128e0462c28618d66c5d395f4276e1b7f56a7d0725e3575cf76610fe200 Read OS arguments and bind operation and query_usage to native exec or the selected byte stream. Route both transports through write_query and finish.
fn main() -> std::process::ExitCode {
    use std::os::unix::process::CommandExt;
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    let name = arguments.first().and_then(|name| name.to_str());
    let op = operation(name, arguments.len());
    if matches!(op, Operation::Version) {
        let mut output = std::io::stdout().lock();
        let result = writeln!(output, "chrono-judge-filemap {}", env!("CARGO_PKG_VERSION"))
            .and_then(|()| output.flush());
        return finish(result, |error| {
            let _ = writeln!(
                std::io::stderr().lock(),
                "failed to write version to stdout: {error}"
            );
        })
        .into();
    }
    if !matches!(op, Operation::Judge | Operation::Prepare) {
        if query_usage(&op, arguments.len()) {
            if matches!(op, Operation::Summary) {
                eprintln!("E_USAGE: impact-summary reads one FILEMAP impact from stdin");
            } else {
                eprintln!("E_USAGE: {} reads one query from stdin", name.unwrap());
            }
            return 2.into();
        }
        let run = |input: &mut dyn std::io::Read| match op {
            Operation::CostData => chrono_judge_filemap::cost_inputs::prepare(input),
            Operation::Evaluate => chrono_judge_filemap::decision(input),
            Operation::Summary => {
                chrono_judge_filemap::impact_summary(input).map_err(|e| e.to_string())
            }
            Operation::Closure => chrono_judge_filemap::graph::query_closure(input),
            Operation::Collection => std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|root| chrono_judge_filemap::collection_tests(&root, input)),
            Operation::NativeImpact => std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|root| chrono_judge_filemap::native_impact(&root, input)),
            Operation::Endpoint => std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|root| chrono_judge_filemap::endpoint_tests(&root, input)),
            Operation::Judge | Operation::Prepare | Operation::Version => unreachable!(),
        };
        let result =
            chrono_bulk::Receiver::from_env(name.unwrap(), 256 * 1024 * 1024, 256 * 1024 * 1024)
                .and_then(|receiver| {
                    let mut input = std::io::stdin().lock();
                    let value = if let Some(link) = &receiver {
                        let bytes = link.read(input)?;
                        run(&mut bytes.as_slice())
                    } else {
                        run(&mut input)
                    };
                    write_query(value, |value| {
                        let mut output = std::io::stdout().lock();
                        if let Some(link) = receiver {
                            let bytes = serde_json::to_vec(&value).map_err(|e| e.to_string())?;
                            link.write(output, &bytes)
                        } else {
                            serde_json::to_writer(&mut output, &value)
                                .map_err(|e| e.to_string())?;
                            output.flush().map_err(|e| e.to_string())
                        }
                    })
                });
        return finish(result, |error| eprintln!("{error}")).into();
    }
    let current = match std::env::current_exe() {
        Ok(path) => path,
        Err(e) => {
            eprintln!("{e}");
            return 2.into();
        }
    };
    let mut command = std::process::Command::new("chrono-harness");
    if matches!(op, Operation::Prepare) {
        if query_usage(&op, arguments.len()) {
            eprintln!("E_USAGE: cost-inputs-v1 reads one query from stdin");
            return 2.into();
        }
        command
            .arg("prepare-command-v1")
            .arg(current)
            .arg("cost-data-v1");
    } else {
        command
            .args([
                "judge-command-v1",
                "chrono-judge-filemap",
                env!("CARGO_PKG_VERSION"),
            ])
            .arg(current)
            .args(["evaluate-data-v1", "E_INPUT"])
            .args(arguments);
    }
    let error = command.exec();
    eprintln!("chrono-harness: {error}");
    2.into()
}
