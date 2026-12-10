# Developing pasmatch

The workspace builds the `pasmatch` CLI from five crates. Game source, compiler
preparation and target-specific evidence live in consuming repositories.

## Crate boundaries

| Crate | Responsibility |
| --- | --- |
| `pasmatch` in `src/` | Pascal declarations and ABI, project inputs, compiler staging and client, PE images, exact matching and shared inspection |
| `pasmatch-cli` in `crates/cli/` | Command parsing and workflow dispatch |
| `pasmatch-tools` in `crates/tools/` | Compiler worker host, Delphi 7 traces, TD32 debug records and full PE layout auditing |
| `pasmatch-fpc` in `crates/fpc/` | i386 ELF objects, private-data discovery, source pairing and relocation verification |
| `pasmatch-compare` in `crates/compare/` | Cached native features, cross-version correspondence and address/name transfer |

The three specialized libraries depend on the core, and the CLI joins them.
`adapters/ida/` contains the IDAPython boundary, and `adapters/resources/` contains
form conversion. Embedded Pascal helpers support compiler hosting and tracing.

Pascal declarations use `DeclKind`, `Annotations`, `DeclData` and recursive
`TypeExpr` values. Fields, parameters and ABI locations remain structured through
layout, staging and matching. Serialization supplies the IDA manifest and other
external report boundaries. The parser retains executable source spans and
balanced blocks, leaving statement and expression compilation to DCC32.

The PE matcher carries native ownership and symbol evidence into both routine
comparison and diagnostics. Paired comparison accounts for complete bounded
code and data. FPC private-object discovery collects interval, relocation and
caller proposals into one address store, with ambiguity and overlap checks before
publishing a round. Cross-version comparison uses cached ranking snapshots,
invalidated when assignments or supporting evidence change.

## Build and checks

Rust 1.90 or newer and a C compiler are required. Run these from the pasmatch
checkout:

```sh
cargo build --locked --release --bin pasmatch
cargo fmt --all --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --all-targets --locked
python3 -m unittest discover -s tests -p 'test_*.py'
```

Workspace lints forbid unsafe Rust and enable additional Clippy checks for
redundant clones, needless collections, manual `let else`, avoidable string
conversion and forgotten debug/TODO macros. Apply the workspace lint configuration
to new crates.

The ordinary Rust and Python suites use authored synthetic inputs.
The incremental compiler regression is opt-in and requires a configured consuming
project. It checks successful builds, a failed edit, recovery and source reverts.

```sh
PASMATCH_TEST_PROJECT=/path/to/project cargo test -p pasmatch-tools --test incremental incremental_dcc_retries -- --ignored --nocapture
```

Compiler controls compile the supplied Pascal fixtures and inspect the output as
binary data. Project verification uses the same approach. Avoid concurrent
compiler jobs that share a project cache.

## Changing matching behavior

Choose regression inputs that exercise the intended invariant, including an
ambiguous or conflicting case when changing identity discovery. Preserve complete
byte accounting, resolved relocation destinations and independent evidence for
mutable objects. A failing compiler invocation must leave a later retry able to
produce a consistent build.

Run pasmatch against a consuming project to check affected behavior. A parser
or staging change should reach `check` and a real build.
A matching change should reach an individual comparison or `match --all` on the
relevant target. Use `verify` for projects whose pinned executable is reproducible.
Project-specific totals and observations belong in that project's documentation.

For cross-version assignment changes, validate against independent MAP identities
or an explicit address crosswalk. When evaluating heuristic identity, hide the
target names that would otherwise supply the answer. Review changes in wrong and
unresolved assignments as well as recovered matches. The
[comparison backlog](../crates/compare/src/TODO.md) records the remaining cases.

## Maintaining a pinned consumer

A consumer pins pasmatch through a Git submodule. Set `PASMATCH_HOME` to a working
checkout to test changes, then commit the shared revision and update the
consumer's pin together with any configuration changes. Keep compiler downloads,
game binaries, IDA databases and build caches outside tracked files.

Update the relevant reference when changing behavior:

- Command workflows and verdicts belong in `docs/matching.md`.
- Manifest settings and runner selection belong in `docs/project.md`.
- Pascal metadata and ownership rules belong in `docs/declarations.md`.
- Crate boundaries and contributor checks belong here.

## Test fixtures

Keep fixtures small and authored for the behavior they test. Optimizer tests build
synthetic trace journals with explicit expected decisions and tiny x86 bodies;
they need no game binaries or captured instruction streams. Keep captures from
third-party programs in the consuming project.
