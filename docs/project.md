# Project configuration

A reconstruction repository contains `project.toml`, maintained Pascal under
`source/`, native evidence under `reference/`, and a local build cache. The shared
toolchain can be pinned as a `pasmatch/` submodule. Compiler preparation belongs
to the reconstruction project because releases often need different libraries,
link order and compiler versions.

## Minimal manifest

```toml
[project]
source = "source"
program = "Example.dpr"
binary = "game/Example.exe"
cache = ".local"
toolchain = "pasmatch"

[compiler]
executable = ".local/compiler/bin/DCC32.EXE"
library = ".local/compiler/lib"
wine = "wine"
flags = ["-$O+", "-$R-", "-$Q-", "-$B-"]
```

Relative paths resolve against the directory containing `project.toml`.
`project.program` is relative to the source directory. If omitted, the toolchain
selects the single `.dpr` there, or uses `Recovered.dpr` for a retained recovery
build. Multiple programs require an explicit selection. Pascal unit filenames
must be unique across the source tree, ignoring case.

Add `project.exclude_source_directories = ["linux"]` when another platform's
units share the tree. These paths are relative to `project.source`.
`project.database` selects an IDA database. `project.bindings` selects an address
overlay produced by `pasmatch compare bindings` for a different native target.

## Additional programs

Use a named program when several Delphi entry points share units. Paths
are relative to the project root. If you use `defines`, set `no_config = false`
in the existing `[compiler]` section so Delphi reads the generated CFG file.

```toml
[programs.viewer]
entry = "apps/viewer/Viewer.dpr"
binary = "game/Viewer.exe"
units = ["source/framework", "source/common"]
defines = ["VIEWER"]
forms_include = "ViewerForms.inc"
```

`pasmatch build --program viewer` stages the shared directories in order.
The DPR directory takes precedence for program-specific units and assets.
The DPR filename determines the output directory, here `<cache>/build/Viewer/`.

Two optional settings control forms and compiler selection.

- `forms_include` generates resource directives for DFMs in the DPR directory
  without a matching Pascal unit. Include the file with `{$I ViewerForms.inc}`
  in the DPR, or omit this setting if every form has a unit.
- `worker` selects a configured compiler variant. Named workers store builds
  under `<cache>/workers/<worker>/build/`. The `--worker` flag overrides this
  selection, including when reusing a build with `--existing`.

Use [candidate discovery](matching.md#named-programs) for an additional
binary that lacks a reviewed native index.

## Compiler and runner

`compiler.executable` and `compiler.library` select DCC32 and its libraries.
`flags` holds the build's initial compiler switches. Directives inside the Pascal
source can refine them. `no_config` defaults to `true`, adding DCC32's `--no-config`
option. Set it to `false` for compilers or prepared configurations that require
their `.cfg` file.

The source files are UTF-8. `source_encoding` controls the staged compiler input,
for example `"windows-1251"` for Delphi 7. `source_crlf = true` requests CRLF in
staged files. `locale` sets the compiler process locale when character conversion
depends on it.

Runner selection follows this order:

1. `WIBO`, then `compiler.wibo`, selects wibo.
2. Otherwise `WINE`, then `compiler.wine`, selects Wine or CrossOver.
3. The default runner is `wine` on `PATH`.

Runner values may name a command on `PATH` or a path. Compiler runner paths
support `~/`. With Wine, `prefix` selects the Wine prefix and defaults to
`<cache>/wineprefix`. `bottle` selects a CrossOver bottle.

The worker starts automatically for compilation. Wine keeps a compiler host
alive to reduce repeated startup time. wibo executes compiler requests directly
through the same worker interface. Inspect or restart it with the project CLI.

```sh
pasmatch worker status
pasmatch worker stop
pasmatch worker start
```

Restart the worker after changing compiler configuration. Named variants override
the compiler executable and library while sharing the other settings.

```toml
[compiler.workers.stock]
executable = ".local/compiler-stock/bin/DCC32.EXE"
library = ".local/compiler-stock/lib"
```

Pass `--worker stock` to a compiler command or set `PASMATCH_WORKER=stock`.
The option takes precedence over the environment. `compiler.layout_worker`
selects the variant for layout and whole-file verification.

## Source staging

The build preserves the project's Pascal declarations and implementations.
Retained matching builds splice temporary anchors into the cache to keep bodies
that the linker would otherwise discard. Ordinary program builds use the
maintained entry point. Keep compiler directives, padding fields, imports and
explicit stub bodies in the source. The [annotation reference](declarations.md)
describes incomplete types and routines.

Some projects also supply declaration files for compiled libraries. Runtime units
backed by configured DCUs and units represented by the library catalog are
resolved through those libraries. `metadata_units` explicitly names additional
declaration-only units. A `.pas` companion with the program's name can describe
native entry symbols without being linked as a unit.

| Setting under `[compiler]` | Use |
| --- | --- |
| `vendor_sources` | Stage third-party Pascal and resources for compilation |
| `raw_vendor_sources` | Stage third-party sources with their original bytes |
| `vendor_source_aliases` | Reproduce compiler-observable vendor paths under wibo or a Wine prefix |
| `library_sources` | Include specific library source files in the staged build |
| `form_resources` | Select reference form resources used during staging |
| `precompiled_units` | Compile selected source units in a dependency build and reuse their DCUs |
| `cached_units` | Retain selected DCUs from a complete seed build for the final pass |
| `implementation_types` | Include implementation-private types in analysis, as `true` or a list of unit names |
| `source_method_order` | Validate annotated fields and newly introduced virtual slots in declaration order |
| `dynamic_array_rtti` | Select `"legacy"` or `"extended"` RTTI for the rebuilt image |
| `stock_match_sources` | Select reference packages or upstream source builds used to verify library routines |
| `stock_match_workers` | Select compiler variants used for those library comparisons |

The DCU settings reproduce observed differences between parsing a type from
source and loading it from a compiled unit. Use them when the target compiler's
behavior requires that distinction.

## Native references and reports

`reference/native_ranges.json` supplies native function boundaries for matching.
`reference/library_matches.json` binds library declarations and reviewed native
code. `reference/native_code_evidence.json` records additional code ownership,
and `reference/unit_ownership.json` supports unit-level coverage. Keep reviewed
evidence with the target whose addresses it describes. IDA can refresh native
ranges through `pasmatch index`.

The following options enable complete linked-image matching and its additional
categories when the project's reference data supports them.

```toml
[analysis]
match_linked_image = true
match_unit_entries = true
match_stock_library = true
match_import_thunks = true
```

`match_linked_image` selects the ordinary program build for source comparison.
The other switches include unit initialization/finalization, stock libraries and
import thunks respectively. Without linked-image matching, source comparison uses
a retained build.

`analysis.scaffold_layouts = true` marks donor layouts awaiting native review and
blocks `sync diff` and `sync apply` until that review is complete.

Whole-file verification requires the target's build identifier, size and SHA-256.

```toml
[target]
build = "example-release"
size = 123456
sha256 = "<SHA-256 of the original executable>"
```

`target.dynamic_array_rtti` can independently select the native image's RTTI
format. The default format on each side is `"extended"`.

`verify` writes `<cache>/verification.json` and succeeds only when the rebuilt
executable matches the pinned size and digest. If the original is present, it
also compares the files directly. `report` uses full routine accounting for
projects with stock-library or import-thunk matching. It can reuse the last
completed full report, so run `match --all` to refresh after editing source.
Other projects generate their progress report after whole-file verification.

## Free Pascal

FPC compilation is supplied by the consuming project. The shared matcher reads
the resulting i386 ELF executable and relocation-bearing object files.

```toml
[fpc]
native = "game/linux/example"
objects = ".local/fpc/units"
linked = ".local/fpc/example"
linked_symbols = ".local/fpc/example.unstripped"
aliases = ["reference/fpc/private-data.tsv"]
unit_ownership = "reference/unit_ownership.json"
platform_unit_dirs = ["source/linux"]
game_unit_dirs = ["source/game"]
```

`objects` accepts an ELF executable, an object file or a directory of `.o` files.
The linked companions supply final addresses and private symbols. `linked_symbols`
must have the same allocated contents as `linked`. `defines` adds conditional
symbols when pairing source declarations with FPC symbols. The unit directory
settings select project and game subtotals in reports.

Use `match --fpc --all --source-pairs` for a complete report including declarations
whose units have yet to compile. The [FPC matching guide](matching.md#free-pascal-elf-matching)
explains private-data bindings and unresolved relocations.

## IDA adapter location

`PASMATCH_HOME` overrides `project.toolchain` when locating the Python
adapters. Without either setting, the CLI searches its executable's ancestors
and their `share/pasmatch` directories. The selected directory must contain
`adapters/`. The ordinary build and matching commands are implemented in Rust.
