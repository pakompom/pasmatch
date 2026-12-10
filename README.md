# pasmatch

A Rust toolkit for reconstructing Delphi programs. It compiles recovered Pascal,
compares native routines and data references, explains differences, and exports
declarations to IDA. It also matches Free Pascal i386 ELF objects and compares
functions across releases and compiler settings.

Each project supplies its source, compiler configuration, native images and
reviewed references through `project.toml`. Explicit Pascal stubs, partial types
and retained routines support recovery from the first function through to a
complete executable.

## Build and use

Rust 1.90 or newer and a C compiler are required. The CLI runs on macOS and Linux;
Delphi compilers run through Wine, CrossOver or wibo. Form export uses Python 3,
and optional database integration uses IDAPython.

```sh
git clone https://github.com/pakompom/pasmatch.git
cd pasmatch
cargo build --locked --release --bin pasmatch
./pasmatch -C /path/to/project check
./pasmatch -C /path/to/project match RoutineName
./pasmatch -C /path/to/project match --all
```

The launcher preserves the current working directory and uses
`target/release/pasmatch`, respecting `CARGO_TARGET_DIR`. Use `-C` to select a
project or invoke the launcher from that project's directory.

Consuming repositories can pin pasmatch as a submodule. Run
`git submodule update --init`, then `python3 setup/setup.py` to prepare the
project's compiler and libraries. Invoke `./pasmatch/pasmatch` from that project,
or put the shared launcher on `PATH`. For local development, `PASMATCH_HOME`
selects another pasmatch checkout and `PASMATCH_BIN` selects a built CLI.

## Workflows

| Command | Purpose |
| --- | --- |
| `check` | Validate declarations, native addresses, layouts and body ownership |
| `match NAME` | Compile and diagnose a routine or selected source file |
| `match --all` | Refresh the complete native routine comparison |
| `match --fpc --all` | Compare named i386 ELF routines using rebuilt objects |
| `build` | Compile the project's retained or linked build |
| `verify` | Compare the complete executable with the pinned target |
| `report` | Export the project's progress report |
| `layout` | Inspect physical code, data, resources and library placement |
| `coverage`, `sizes`, `signatures` | Audit declarations, native byte ownership and ABI evidence |
| `explain` | Diagnose Delphi 7 code generation using a compiler trace |
| `td32`, `resources` | Read original debug records and extract editable forms |
| `compare` | Find and review correspondences across native binaries |
| `sync` | Preview or apply declarations and types in IDA |

See [project configuration](docs/project.md), [Pascal annotations](docs/declarations.md),
[matching and diagnostics](docs/matching.md), and the
[contributor guide](docs/development.md). Every command also has `--help`.

## Projects

- [Space Rangers](https://github.com/pakompom/SpaceRangers1_decomp)
- [Space Rangers HD](https://github.com/pakompom/SpaceRangersHD_decomp)
- [Cossacks 3](https://github.com/pakompom/Cossacks3_decomp)

Licensed under the [MIT license](LICENSE). Dependencies retain their own licenses.
