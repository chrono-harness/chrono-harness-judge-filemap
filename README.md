# chrono-harness-judge-filemap

[简体中文](README.zh-CN.md) · [Setup and checks](.chrono-harness/USAGE.md) · [Specification](spec/catalog.json)

FILEMAP computes the impact of changes and the tests required by the registered graph.

## Trace a selected test

Follow [setup](.chrono-harness/USAGE.md) and run `mise exec -- ./check.sh` at the repository root. The check installs pinned Verus from mise and selects graph and key comparison proofs and native consumers by change.

1. In the host repository root send a JSON object to `chrono-judge-filemap endpoint-tests` on stdin. Set `config` to the registration entry, `base` and `candidate` to full Git commit IDs and `witnesses` to true.
2. FILEMAP reads registrations, trees and declared semantic documents at the fixed revisions. Read all `findings` before using `tests` and `retired_tests`. Stop on any error finding. For read or decoding failure, inspect stderr and exit 2, correct the input and repeat the query.
3. In `witnesses`, verify the two commits and scheduling mode. Find the test's seeds in `impact.closure.reached`. Follow `closure.predecessors` back to `seed_causes` and compare endpoint sources in `edges` and `records`. For removed tests consult `retired_tests`. Execution requires the unit receipt. Omitting the witness request omits this explanation.

For example, deleting a test edge can affect selection even when no source file changes. Trace the original edge at the base, then check whether its target is still a registered test in the candidate.

## Run offline queries

FILEMAP alone supports `--version`, `impact-summary` and `closure-v1`. For `E_USAGE`, remove extra arguments and supply the query on stdin.

Large scoped judge results can carry `records` as `rows`, `target_index_v1` and `records_sha256`. Each target maps to its sorted endpoint slots in record ID order, base then candidate, skipping absent endpoints. The index is canonical JSON in one hex-encoded gzip member. Its encoded bytes, decoded JSON and reconstructed target strings each have a 64 MiB limit. The decoder checks the digest of the expanded record map before projecting a summary. Use the same FILEMAP version for evaluation, native replay, cost preparation and summary queries. The decoder also accepts plain records. Serializing a decoded `Impact` or requesting endpoint witnesses gives plain records.

A large scoped result can replace `closure` with `closure_v1`. Its `gzip_hex` holds one gzip member of the canonical closure JSON. Its `sha256` binds those uncompressed bytes. Both the hex and decoded JSON are bounded at 64 MiB. FILEMAP only tries this for closures of at least 1 MiB and keeps the inline form unless packing saves space. `decode_impact` restores every ordered cause, predecessor and traversed edge before use. A mixed representation, missing inventory digest, trailing data or digest mismatch fails decoding. Endpoint witnesses and `closure-v1` query results stay inline.

For unscoped judgments with at least 4,096 nodes, `full_inventory_v1` carries the complete records and nodes in one bounded gzip member with an expanded map digest. Only matching file records and equal endpoint definitions share a template. All exceptions and reference memberships survive. Use `decode_impact` to recover the complete `Impact` or `impact-summary` for the validated projection. Use the same FILEMAP version for evaluation, summary and cost preparation.

### Summarize an impact report

`chrono-judge-filemap impact-summary` parses the whole stdin JSON as `Impact` before emitting one JSON object on stdout. Projects consumes key-sorted `reached` and original-order `retired_tests`. Cost also needs the original `schema`, `delta` and `tests`, plus `required_tests` projected to node names in original order. Consumers decide which preserved schema strings they support. Success exits 0. Input or output errors go to stderr with exit 2.

### Explore the graph

Give `closure-v1` edge arrays `base` and `candidate`, a `seeds` array and boolean `reachable_only` on stdin. Edges carry `from`, `kind` and `to`. Seeds carry `id`, `node`, `reference` and `reason`. An ID can repeat for one node. If it names different nodes, both modes report `E_SEED_ID_CONFLICT` and both nodes on stderr with exit 2. Correct the ambiguous seed identity.

Read `selected_tests`, `reached` and endpoint-tagged `edges` on stdout. True restricts edges to those leaving reachable nodes. False returns all edges and `closure` with predecessors and traversal records.

## Schedule and collect checks

FILEMAP sets `CHRONO_IMPACT_VIEWS_GZIP=1` only for the registration command `impact-views-v1`. The runner applies the configured command limit to the transmitted bytes. FILEMAP accepts plain JSON or one complete gzip member, caps the decoded JSON at 256 MiB, and rejects corrupt streams, extra members and trailing bytes before checking the endpoint identities. Large hosts need a registration release supporting this option. Git facts retain their existing limits.

Set `"scheduling":true` in `endpoint-tests` for full CI scheduling. FILEMAP interprets both endpoints under scheduling rules and adds `reached`, `changed_paths` and its own `git_facts`. When reopening the Git reader it forwards the observed inherited environment to registration. Unset variables and excluded credentials remain absent. Readers resolve literal values from each endpoint configuration.

Run `collection-tests-v1` in the host root with a `request` bound to this checkout and collection scope. Optional `migration` supplies registered `units` and the `originals` inventory. Collection validates effective inputs and returns `tests`, `retired_tests`, `findings`, `reached` and `git_facts`. Both queries read JSON from stdin, exit 0 on success and explain failures on stderr with exit 2. Handle all error findings even after a successful query.

For cross-platform aggregation, `native-impact-v1` recomputes an original unit's full impact. Supply the current collection `request`, the unit's `native_request_id` and Registration's validated `registration` projection. Include `request_id`, base then candidate `commits` and `impact_views` with native environments. The program checks fixed trees and full DELTA in the current checkout and runs classification and impact on the projection. Verify stdout's `impact` against the full original and review `findings` and `git_facts`. Argument or input errors exit 2.

### Check host dependencies

Endpoint queries, scheduling and collection use pinned `chrono-judge-registration impact-views-v1` from PATH. FILEMAP gets the original registrations at both commits. Registration returns node definitions, test ownership and interpreted registrations for closure and selection. Endpoint queries and the judge also ask pinned `chrono-judge-mixed` for semantic documents and rule classification. FILEMAP reads the requested files in the current Git context and uses returned policy paths to select workflow tests.

Formal evaluation and offline collection first verify the base tree, candidate tree and complete ordered DELTA. Registration replies must retain both commits and applicable request IDs. Evaluation also needs registration views. For simultaneous failures, the judge prioritizes observation, then closing the reader, then evaluation. It preserves collected Git records. It keeps codes beginning with `E_SEMANTIC_` in the first field and uses `E_INPUT` for other evaluation failures.

### Prepare costs

`cost-inputs-v1` accepts a sealed judge request, reads original-order endpoint files and nodes from Registration's `filemap-views` and checks prerequisite FILEMAP results and full DELTA. At least one impact must match and every other prerequisite supplying impact must agree. Duplicate registration response fields at any depth cause failure. Serde adapters read JSON fields and compare full values. Two Verus roots verify prerequisite selection. Success returns affected nodes, tests, bindings and original Git observations.

For a single query the caller may set `CHRONO_BULK_V1` through the pinned `chrono-bulk` library. Each direction uses the original bytes on the pipe below 64 MiB and within the stream budget. Otherwise the pipe carries an 80-byte receipt for a private file. The receiver verifies the operation, directory, file, byte count and SHA-256 before decoding. A failed process, invalid receipt or insufficient budget stops the call. A new exchange binds each nested Registration or Mixed query. The 256 MiB transfer ceiling leaves sealed `filemap-views` input at 64 MiB and retains the decoded view limit. For `cost-inputs-v1`, use Runner's `prepare-command-v1` binding. Without an offer, direct CLI input and output remain unchanged.

Product and tests build independently with locked crates.io packages and a fixed Git revision of chrono-bulk. The native judge and cost command use the runner installed on the host PATH for sealed requests, limits and native responses. One `git-facts-v1` session reads fixed commits. Registration and Mixed run via `run-command-v1` under host time and output limits and executable digests. Close the reader and collect its actual exit status at completion.

## Interpret the evidence

For sibling `filemap.*.json` files such as `.chrono-harness/filemap.project.json`, each endpoint's impact record carries the source file in `path` and the registration judge's original JSON Pointer in `source_pointer`. Moving a row across files produces a `/$registry_path` change and selects tests using both endpoints' declarations. Reordering rows in the same file preserves the selection. Findings can cite a changed fragment directly. For a fragment outside the delta, the finding cites the endpoint's FILEMAP root and the impact record locates the original row.

### Traversal and test obligations

Impact and `closure-v1` share traversal from all seeds over a finite graph. Causes for every reached node and original typed edge are exactly the seed IDs that can reach it. Deduplicate equal IDs. Disconnected seeds affect only their reachable subgraphs. Verification ties actual FIFO indices and original adjacency rows to the public sparse tables. Each valid ID in `closure.predecessors` retains the corresponding queue root and every predecessor edge. Repeated IDs at the same root keep one tree. Verus verifies dictionary writes and the returned value. The standard library and serde_json encode JSON.

A single pass over traversed original edges builds `required_tests`, `tests` and `retired_tests`. Sort and deduplicate `test-execution` targets by original node name and attach all matching original edges. Targets registered as candidate tests enter `tests`. The rest enter `retired_tests`.

Seed identities for changed files, registrations and edges encode `[reference, reason, node]`. Verus checks the actual encoder field order, every DELTA file and both endpoints of changed edges. serde_json encodes strings. Native tests decode actual IDs containing quotes, backslashes, newlines and Unicode.

### Inventory and records

Unit reporting and cross-platform recomputation first read both full registrations. They emit nodes reached by DELTA, their outgoing edges, all changed records and records pointing to reached nodes. `inventory_sha256` hashes the full records, nodes and edges tuple in serde_json encoding order with SHA-256. Recalculation detects changes even in unreached registrations. Unscoped formal checks retain both full graphs. Judges with the same view from a direct dependency reuse that original. Downstream judges relying on FILEMAP alone still receive copies.

At each endpoint, table and field selection determine the types in `records`. Verus checks target rows for costs and owners, exact artifact output and plan operation matches, scheduling conflict links and inherited environment names. Both active roots compile production `records.rs`. Tables and arrays come from interpreted registration responses. serde_json observes strings, fields and rows. The standard library deduplicates and sorts final targets.

Offline impact and command boundary tests use public endpoint examples in `crates/judge-filemap-tests/tests/fixtures/registration-standard.json`. The neighboring `registration-variants.json` stores named changes as JSON Patch.

<a id="本仓本地检查的清理"></a>
## Preserve local check results

The worktree lease covers the entire check. Under `.chrono-harness/state/`, `preparation/` holds prepared inputs and original reports, `filemap/` holds unit results and `collection/` holds aggregation. Preparation creates `filemap-proofs/` for both proof libraries and dependency lists. The native check verifies compiler inputs file by file. Maintenance reclaims the directory after the check. Native builds use `.chrono-harness/native-check/`. Copy needed results to durable storage before daily cleanup.

Run `mise exec -- chrono-worktree maintain --host-root . --config .chrono-harness/worktree.json` in the primary checkout for one maintenance cycle. The exclusive worker checks identity, leases and source preservation. Items in one calendar batch share a deadline. The running scheduler reclaims registered idle directories under an exclusive lease. Check, archive and explicitly adopt directories predating registration.

Ordinary task worktrees become eligible after 24 hours once unique source is safe. Protect originals still in use. Worktree logs and disposition reports rotate after the daily window and current users finish. Packages live in shared mise storage. The local bin directory holds links.

## Maintain the specification

Update behavior, acceptance criteria and dependencies in the implementation PR. Keep the [English catalog](spec/catalog.json) and [Chinese translation](spec/catalog.zh-CN.json) aligned by requirement ID. From the organization entry repository run `mise exec -- chrono-spec list judge-filemap` to browse the registered requirements. See the [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).
