# Matching and diagnostics

Use a routine comparison while recovering code, then broaden the check as its
supporting declarations and dependencies become available. Commands below run
from a consuming project's root with the shared `pasmatch` launcher on `PATH`.
When pasmatch is a submodule, invoke `./pasmatch/pasmatch` instead. The launcher
preserves the working directory; `-C PATH` selects a different project.

## Recovering a routine

```sh
pasmatch check
pasmatch match TReader.ReadHeader
pasmatch match 401000 --details
pasmatch match --all
```

`check` validates native declarations, type layouts and body markers. The selected
Pascal compiler checks implementation expressions and statements. `match` compiles
the source, identifies the selected native and rebuilt bodies, and shows differing
instructions or references. A selector can name a routine or native address, or
point to a source file or directory.
`--verbose` prints individual verdicts in broader comparisons.

A retained build adds temporary address anchors so the linker keeps recovered
routines that the program does not yet call. With
`analysis.match_linked_image = true`, matching uses the ordinary executable and
its actual unit dependencies. `build` follows the same configuration, while
`verify` and `layout` use the ordinary executable build. Both modes use the
maintained Pascal source.

An exact routine verdict requires complete bounded bytes, instruction operands,
relocation positions and resolved reference identities. Raw byte equality and
resolved relocation equality are recorded separately where the report supports
them. Instruction similarity and changed-call diagnostics help locate differences.
An unresolved reference prevents a verified verdict even when the surrounding
instructions agree.

For partial recovery, keep explicit stub bodies, `@unrecovered` and `@scaffold`
markers, and the known portions of `@partial` types. The report distinguishes
those bodies from recovered code, as described in [Pascal annotations](declarations.md).

## Named programs

Use `--program` to compare an [additional executable](project.md#additional-programs)
with its original before you have a reviewed native index.

```sh
pasmatch match --program viewer --all
pasmatch match --program viewer --existing TViewerForm
pasmatch match --program viewer --existing -v
```

The first command builds the program. The others reuse the last build
and show individual routines. Filter by part of a unit or routine name
or by a hexadecimal native address. Use `-v` to list all routines.
Filters leave the totals and whole-file comparison unchanged.

**Whole file** counts identical bytes at the same file offsets, including
headers, resources, relocations and any overlay. Extra bytes in either file
count as differences. This comparison is independent of routine discovery.

**Routine candidates** come from the rebuilt MAP file. Each span runs to
the next public symbol or the end of the unit and includes padding and inline
data. The matcher uses published methods, program-specific annotations,
byte patterns and references to locate spans in the original. Addresses in
shared units belong to the primary program.

- `Raw` spans match byte for byte.
- `Relinked` spans allow HIGHLOW relocations and external near calls or
  jumps to change targets. Local offsets, relocation positions and one-to-one
  address mappings must agree.
- `Candidate bytes` measures the share of rebuilt routine bytes in those two
  categories. The `project` subtotal includes program-specific and shared
  units. A vendor implementation counts as library code even when a shared
  unit declares its symbols. Program-specific units take precedence over both.
  The `linked` subtotal adds libraries and compiler helpers.
- `Original CODE` measures coverage of the original executable section.
  Overlapping ranges count once. The section can also contain class metadata.

Discovery excludes unit initialization and finalization entries from the
routine totals. Candidate addresses and boundaries can remain unconfirmed,
so discovery leaves the verified project report and bindings unchanged.

## Reading progress

`match --all` refreshes `<cache>/report.json`. The full report can include source
routines, unit entries, import thunks and stock libraries according to the
project's configuration. Native byte totals account for owned instruction spans
so overlapping entry points do not multiply the denominator.

`report` exports the configured progress representation. For projects with stock
or import matching, it can reuse the last completed full report and says so in
its output. Run `match --all` when current source changes need verification.
Projects using whole-file progress run their configured layout build and verify
the pinned executable; see [report settings](project.md#native-references-and-reports).

Use the following commands to examine different parts of the reconstruction:

```sh
pasmatch coverage
pasmatch sizes
pasmatch signatures
pasmatch layout --details
pasmatch layout --at 401000
pasmatch verify
```

`coverage` audits declarations and unit evidence. `sizes` measures unique native
instruction storage. `signatures` inspects entry registers and stack cleanup.
`layout` compares the full linked image, including resources and physical
placement, and can inspect an existing executable with `--executable PATH`.
`verify` requires complete file equality with the pinned target size and SHA-256.

`--refresh-stock` recomputes compiled library proofs when running `match`.
Projects provide the library catalog, any vendor sources and the relevant
compiler variants. These proofs retain their input identity in the saved cache.

## References and native bytes

The PE matcher resolves references through native and rebuilt symbols, declared
storage, imports, class metadata and literal contents. A declared constant with
pointers is compared between fixups, then each pointer target is checked on both
sides. References to other declared constants recurse through their contents.
Unknown targets, cycles and fixups crossing object boundaries remain unresolved.
Typed layouts supply pointer locations where relocation information is absent.

Array operands can encode an address before the declaration's base when the
index has a nonzero lower bound. Matching considers the declared element stride,
access width and source indexing offsets. Overlapping candidates remain
ambiguous unless a reviewed `@indexrefs` operand identifies the storage.

### Dormant code and inline data

A bounded routine can contain instructions after an unconditional branch, inline
jump or exception tables, and compiler string pools. The paired PE comparison
walks both instruction streams, accounts for reviewed inline data, and decodes
remaining code gaps. It compares each fixup and directly encoded branch
against the corresponding internal offset or resolved external identity.

An indirect jump ends a reachable block. The complete comparison still has to
account for the rest of the indexed routine and its bounded MAP contribution.
Trailing alignment is checked separately from owned body bytes. A trailing
Delphi AnsiString pool must contain complete aligned records with valid lengths,
terminators and padding, referenced by a resolved operand in that routine.

For a library routine's inline assembler data, `stock_inline_data` in
`reference/library_matches.json` records its qualified `symbol` and ordered
`offsets` pairs. Starts are inclusive and ends exclusive. Ranges must fit the
native routine and be disjoint from decoded code and recognized tables.

Reviewed additional code belongs in the consuming project's
`reference/native_code_evidence.json`. Its `input_sha256` identifies the native
image. Each optional `code_regions` entry contains the native `routine` address,
ordered `ranges` of inclusive starts and exclusive ends, and a `reason` citing
concrete disassembly or debug evidence. Regions must decode completely inside
the indexed routine, without overlap with each other or with `not_code` ranges.
The comparison still verifies their bytes and reference destinations.

## Free Pascal ELF matching

The FPC matcher reads the project's `[fpc]` settings and its existing compiled
objects. FPC builds remain project commands because compiler version, unit order,
platform libraries and linker startup objects affect their output.

```sh
pasmatch match --fpc --all
pasmatch match --fpc UnitName
pasmatch match --fpc 089E9570 --details
pasmatch match --fpc --all --source-pairs
pasmatch match --fpc --all --objects .local/fpc/engine
```

The native input must be a linked i386 ELF with sized function symbols. Object
files retain relocation destinations and addends, including references removed
from a stripped executable's symbol table. Each comparison checks the entire
named routine and every relocation. A linked rebuilt ELF can also be compared
explicitly through `--objects`.

Public ELF names use case-sensitive identity. Private initialized data, RTTI,
VMTs and BSS objects share one address store. A fixed-point loop gathers proposals
from section intervals, relocated object contents and independent caller
references. Competing proposals pass ambiguity and overlap checks together.
Caller-derived evidence excludes the routine that supplied it from proving
itself. A unique address or matching size alone is insufficient to identify
ambiguous mutable storage.

A full run writes `<cache>/fpc/report.json`. It includes all named, sized native
functions, rebuilt-only functions, per-unit totals, and the first differing or
unresolved reference in paired bodies. Raw-exact and relocation-verified counts
cover complete functions. Native totals include unpaired functions. Configured
project and game subtotals retain their own native-byte denominators.

`--source-pairs` also pairs qualified Pascal headings and signatures with native
FPC symbols. It can inventory source before all units compile. Source pairing
establishes a declaration identity, while the compiled comparison establishes a
verified body. `--source-anchors` supplies additional cross-build registration
and class evidence for that lookup.

### Reviewed private data

Use `[fpc].aliases` or repeated `--alias PATH` arguments for reviewed TSV bindings.
The first two columns contain a rebuilt symbol and its native symbol or a
`0x`-prefixed address. A `built_symbol` header, blank lines and `#` comments are
accepted. Conflicting bindings for the same rebuilt name produce an error.

```text
built_symbol	native_symbol
REBUILT_NAME	NATIVE_NAME
REBUILT_PRIVATE_TABLE	0x08123456
```

A numeric binding is a reviewed initialized-data root. Every supplied definition
must verify its complete initializer, including referenced strings and the
linked companion's relocation targets. Multiple roots must agree on pointer
sharing and object boundaries. Failed or conflicting roots do not publish partial
identities. Add a binding only with evidence for the intended object, and keep
that evidence in the project's existing research or reference documentation.

Whole-file equality is a separate check on the linked executables. A verified
relocated routine may reside at another address or use a different resolved
absolute pointer value.

## Compiler and debug diagnosis

`explain` traces the supported Delphi 7 compiler and compares its decisions with
both complete instruction streams. It is useful for register allocation,
argument placement and instruction-order differences after the source-level
operation is understood.

```sh
pasmatch explain TReader.ReadHeader
pasmatch explain TReader.ReadHeader --layout --rebuild
```

`--layout` traces the ordinary program build. `--rebuild` includes preceding
compiler arena history through a full rebuild. `--refresh` recaptures the trace.
The trace helper depends on the observed Delphi 7 compiler internals.

For an original executable carrying Delphi FB09 records, `td32` reads procedure
signatures, locals, types and source lines. `--compare` compares the selected
records with a rebuilt debug executable.

```sh
pasmatch td32 game/Original.exe TReader.ReadHeader --asm
pasmatch td32 game/Original.exe TReader --type
pasmatch resources game/Original.exe --source source/forms --reference reference/forms
```

`resources` exports editable forms and the native resource evidence needed for
binary round trips. Its embedded Python adapter requires `python3` and verifies
the decoded forms by re-encoding them before export.

## Cross-version comparison

`compare` works with cached native feature indexes. It uses function bodies,
control flow, calls, literals, registrations and class ownership to propose
correspondences between releases or compiler settings. The saved report includes
assigned pairs, candidates and supporting evidence.

```sh
pasmatch compare index game/First.exe --db game/First.i64 --map reference/First.map -o .local/compare/first.json
pasmatch compare index game/Second.exe --db game/Second.i64 --map reference/Second.map -o .local/compare/second.json
pasmatch compare pair .local/compare/first.json .local/compare/second.json -o .local/compare/pair
pasmatch compare show .local/compare/pair/matches.json TReader.ReadHeader
```

Indexes can also obtain native boundaries from `--functions` or `--db`. `--source`
adds maintained source labels. `--via` uses an intermediate indexed build to
corroborate pairings. `matrix` compares all pairs and measures agreement through
other versions.

Assignments are inferred identities that need review before transferring names
or addresses. `compare validate` evaluates them against unique MAP identities
or an explicit truth mapping. `compare bindings` creates a target-address overlay
for source reuse. `compare remap` inventories or applies an explicit address
crosswalk, and `compare apply` transfers reviewed names to IDA. Each command's
help lists its required inputs; the [comparison backlog](../crates/compare/src/TODO.md)
describes outstanding identity cases.

## IDA

Source validation and exported declarations work without opening IDA.

```sh
pasmatch sync check
pasmatch sync header
pasmatch sync manifest
```

Synchronization uses IDA's batch mode and the included IDAPython adapters. Set
`IDA` to the IDA executable, or put `idat` on `PATH`, and select an existing
database with `project.database` or `--db`. Close that database in interactive
IDA before applying changes.

```sh
pasmatch sync diff --details
pasmatch sync apply
```

`sync diff` previews changes. Managed declarations retain their last applied
state, so independent IDA edits appear as conflicts with the source value.
Reconcile them in Pascal or select a source value with `--take-header KEY`.
`sync apply` works on a temporary database copy and saves it back after a
successful import. `pasmatch index` refreshes native function ranges from the
annotated database.
