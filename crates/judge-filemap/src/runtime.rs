//! Clients for the installed runner's fixed Git reader and bounded command transport.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
/// Validate the two wire limits in protocol order before starting the runner.
pub(crate) fn command_limits(timeout: Option<u64>, limit: Option<u64>)
    -> (out: Result<(u64, u64), &'static str>)
    ensures out == match (timeout, limit) {
        (None, _) => Err("invalid protocol timeout"),
        (Some(_), None) => Err("invalid protocol output bound"),
        (Some(seconds), Some(bytes)) => Ok((seconds, bytes)),
    },
{
    let seconds = match timeout { Some(n) => n, None => return Err("invalid protocol timeout") };
    match limit {
        Some(bytes) => Ok((seconds, bytes)),
        None => Err("invalid protocol output bound"),
    }
}

pub fn terminated(frame: &[u8]) -> (complete: bool)
    ensures complete == (frame.len() > 0 && frame@[frame.len()-1] == 10),
{
    !frame.is_empty() && frame[frame.len()-1] == 10
}

/// A failed transport owns its diagnostic, even when sending its input also failed.
pub fn transport_result<E, F: FnOnce() -> E>(success: bool, write: Result<(),E>, error: F)
    -> (result: Result<(),E>)
    requires !success ==> error.requires(()),
    ensures success ==> result == write,
        !success ==> (result matches Err(e) && error.ensures((), e)),
{
    if success { write } else { Err(error()) }
}

pub enum Output<'a> { Invalid, Success(&'a [u8]), Failure(&'a [u8]) }

pub fn command_output(bytes: &[u8], stdout: usize, stderr: usize, code: i32)
    -> (output: Output)
    ensures if stdout as int + stderr != bytes.len() { output is Invalid }
        else if code == 0 { output matches Output::Success(raw) && raw@ == bytes@.take(stdout as int) }
        else { output matches Output::Failure(raw) && raw@ == bytes@.skip(stdout as int) },
{
    if !complete_frame(stdout, stderr, bytes.len()) { return Output::Invalid; }
    let (out, err) = bytes.split_at(stdout);
    if code == 0 { Output::Success(out) } else { Output::Failure(err) }
}

/// A complete response contains exactly the declared stdout and stderr bytes.
pub fn complete_frame(stdout: usize, stderr: usize, bytes: usize) -> (complete: bool)
    ensures complete == (stdout as int + stderr == bytes),
{
    stdout <= bytes && stderr == bytes - stdout
}
}

#[cfg(not(verus_keep_ghost))]
use crate::Delta;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde::de::DeserializeOwned;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub(crate) struct Snapshot {
    pub values: BTreeMap<String, Value>,
    pub originals: BTreeMap<String, String>,
    pub effective_path: String,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Reader {
    child: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
    pub bound: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Reader {
    // verus-boundary 8e020c03ce0cf037dc3f0ec003881aad3e1dbfcb56c3f6916102b83df2e48e60 Open the runner child and its stdin and stdout pipes, then read the Git binding observation.
    pub fn open(root: &Path, header: Value) -> Result<Self, String> {
        let mut child = Command::new("chrono-harness")
            .arg("git-facts-v1")
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("chrono-harness git-facts-v1: {e}"))?;
        let input = child.stdin.take();
        let output = BufReader::new(child.stdout.take().unwrap());
        let mut reader = Self {
            child,
            input,
            output,
            bound: false,
        };
        #[derive(Deserialize)]
        struct Opened {
            bound: bool,
        }
        reader.bound = reader.call::<Opened>(header)?.bound;
        Ok(reader)
    }
    // verus-boundary b5059b0586cad55c505b480d524470f57e5e420914db71231980dd0ab54d4f16 Write one JSON line and deserialize a Git facts reply after terminated.
    fn call<T: DeserializeOwned>(&mut self, command: Value) -> Result<T, String> {
        let stdin = self.input.as_mut().unwrap();
        serde_json::to_writer(&mut *stdin, &command).map_err(|e| e.to_string())?;
        stdin
            .write_all(b"\n")
            .and_then(|_| stdin.flush())
            .map_err(|e| e.to_string())?;
        let mut line = Vec::new();
        self.output
            .read_until(b'\n', &mut line)
            .map_err(|e| e.to_string())?;
        if !terminated(&line) {
            return Err("E_PROTOCOL: incomplete Git facts response".into());
        }
        serde_json::from_slice::<Result<T, String>>(&line)
            .map_err(|e| format!("E_PROTOCOL: {e}"))?
    }
    // verus-boundary eff9df05750dee4a3afb655493c21ca24f14558a23ada529de042f351764d773 Send the registry-snapshot request through the Git reader.
    pub fn snapshot(&mut self, endpoint: &str) -> Result<Snapshot, String> {
        self.call(json!({"op":"registry-snapshot","endpoint":endpoint}))
    }
    // verus-boundary 1057ab054db8dab499b75addb80ae1ff9531b2b0f12401f86329e2b4917fe844 Request the fixed endpoint tree from the Git reader.
    pub fn verify_tree(&mut self, endpoint: &str) -> Result<String, String> {
        self.call(json!({"op":"verify-tree","endpoint":endpoint}))
    }
    // verus-boundary 83d806acfe8dde7b880cef96179e160184b9fe7c219dd2ba62682012c6964bfe Read the original Git change list from the runner.
    pub fn delta(&mut self) -> Result<Vec<Delta>, String> {
        self.call(json!({"op":"delta"}))
    }
    // verus-boundary f9388b270d3685cd1c63dfa8c55885a84047efa5eb785eb9550ebd16de633348 Read a JSON blob for the requested Git endpoint and path.
    pub fn document(&mut self, endpoint: &str, path: &str) -> Result<Value, String> {
        self.call(json!({"op":"json-blob","endpoint":endpoint,"path":path}))
    }
    // verus-boundary a62099a41b85b1f638ea40045901ff0ac2725b2e433bfaebffeacf4e14f87396 Collect native Git process observations.
    pub fn observation(&mut self) -> Result<Value, String> {
        self.call(json!({"op":"observation"}))
    }
    // verus-boundary 646f205840036e598f59ec20ae14209f88226d5ff31d86fc1262c3317dccb5f1 Close stdin, join the runner child and report its OS exit.
    pub fn close(mut self) -> Result<(), String> {
        drop(self.input.take());
        let status = self.child.wait().map_err(|e| e.to_string())?;
        if status.success() {
            Ok(())
        } else {
            Err(format!("git-facts-v1 exited {status}"))
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Reader {
    // verus-boundary cc721c2205a6added19ec0ee5e33a10daa86ecc1104f9127f3f394b43bc918c4 Close the child pipe and wait during Rust drop.
    fn drop(&mut self) {
        drop(self.input.take());
        let _ = self.child.wait();
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Program {
    path: PathBuf,
    digest: String,
}
#[cfg(not(verus_keep_ghost))]
impl Program {
    // verus-boundary 3485e8c60959aabd5df64e36d4ed745e2d4a958a931207a12c10118f1b35721f Resolve a program against the supplied or ambient OS path and hash the executable file.
    pub fn resolve(root: &Path, name: &str, search: Option<&str>) -> Result<Self, String> {
        use sha2::{Digest, Sha256};
        let env = search
            .map(std::ffi::OsString::from)
            .or_else(|| std::env::var_os("PATH"))
            .ok_or("PATH is missing")?;
        let root = std::env::current_dir()
            .map_err(|e| e.to_string())?
            .join(root);
        let path = std::env::split_paths(&env)
            .map(|dir| root.join(dir).join(name))
            .find(|p| p.is_file())
            .ok_or_else(|| format!("executable not found: {name}"))?;
        let mut file = fs::File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut hasher = digest_io::IoWrapper(Sha256::new());
        std::io::copy(&mut file, &mut hasher).map_err(|e| e.to_string())?;
        Ok(Self {
            path,
            digest: hex::encode(hasher.0.finalize()),
        })
    }
    // verus-boundary 8bd70837bd304fdaa1e2b7f7c969bccf1b8ce5bdbdca855c7e8370d243ef6884 Run the subprocess with command_limits, pass streams to transport_result and command_output and decode errors.
    pub fn run(
        &self,
        root: &Path,
        operation: &str,
        env: &BTreeMap<String, String>,
        policy: &Value,
        input: &[u8],
    ) -> Result<Vec<u8>, String> {
        let (timeout, limit) = command_limits(
            policy["timeout_seconds"].as_u64(),
            policy["stdout_limit_bytes"].as_u64(),
        )?;
        let header = json!({"program":self.path,"args":[operation],"env":env,"timeout_seconds":timeout,"output_limit_bytes":limit,"expected_sha256":self.digest});
        let mut child = Command::new("chrono-harness")
            .arg("run-command-v1")
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("chrono-harness run-command-v1: {e}"))?;
        let mut send = child.stdin.take().unwrap();
        // The transport reads the complete frame before producing either output stream.
        let written = serde_json::to_writer(&mut send, &header)
            .map_err(|e| e.to_string())
            .and_then(|_| {
                send.write_all(b"\n")
                    .and_then(|_| send.write_all(input))
                    .map_err(|e| e.to_string())
            });
        drop(send);
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        transport_result(out.status.success(), written, || {
            String::from_utf8_lossy(&out.stderr).trim_end().to_owned()
        })?;
        #[derive(Deserialize)]
        struct Lengths {
            exit_code: i32,
            stdout_length: usize,
            stderr_length: usize,
        }
        let mut bytes = out.stdout.as_slice();
        let mut line = Vec::new();
        bytes
            .read_until(b'\n', &mut line)
            .map_err(|e| e.to_string())?;
        let lengths: Lengths = serde_json::from_slice(&line).map_err(|e| e.to_string())?;
        match command_output(
            bytes,
            lengths.stdout_length,
            lengths.stderr_length,
            lengths.exit_code,
        ) {
            Output::Invalid => Err("E_PROTOCOL: command stream lengths differ".into()),
            Output::Success(stdout) => Ok(stdout.to_vec()),
            Output::Failure(stderr) => {
                let message = std::str::from_utf8(stderr)
                    .map_err(|e| e.to_string())?
                    .trim_end();
                Err(if message.is_empty() {
                    format!("{operation} exited {}", lengths.exit_code)
                } else {
                    message.into()
                })
            }
        }
    }
}
