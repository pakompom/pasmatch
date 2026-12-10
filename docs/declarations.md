# Pascal declarations and native annotations

The toolchain reads ordinary Pascal declarations and native annotations in
comments. DCC32 compiles the maintained source. Annotations supply native
addresses, layout and ownership evidence for matching and IDA.

## Source structure

Units use their ordinary `interface`, `implementation`, `initialization` and
`finalization` sections. The parser reads interface declarations, addressed
implementation-private storage and routines, and nested routine declarations.
`compiler.implementation_types` enables implementation-private types when needed.

Put a native routine address on its declaration and bracket its recovered
implementation with ownership markers.

```pascal
procedure ReadHeader; // @addr $00401000

implementation

{ @routine $00401000 ReadHeader }
procedure ReadHeader;
begin
  { recovered implementation }
end;
{ @end $00401000 }
```

The ending address must match the opening address. Markers must be disjoint and
each native address must have one owner. Methods use analysis names such as
`TReader_ReadHeader` in ownership markers while retaining `TReader.ReadHeader`
in Pascal. The program's `.dpr` can own its main block and helper routines in
the same way.

Use `@nested $Address Name` inside an owned parent for a recovered nested routine.
Its local declaration carries `@addr` and any ABI annotations. Use
`@unrecovered $Address Name` for an unrecovered routine with an explicit stub.
The unpaired form claims the following implementation.

```pascal
{ @unrecovered $00401100 ReadPayload }
procedure ReadPayload;
begin
  MissingImplementation($00401100);
end;
```

`MissingImplementation` is supplied by the project. Its failure behavior remains
visible in the Pascal source. Unrecovered bodies are excluded from recovered-byte
totals. A donor body with no established native address uses
`{ @scaffold ReadPayload }` and `{ @endscaffold ReadPayload }`. A nested donor uses
`@nested-scaffold Name` inside its parent. A target binding overlay can assign a
scaffold to another build without editing its maintained markers.

Wrap analysis-only declarations in `{$IFDEF DECOMP_METADATA}`. The toolchain reads
that branch for native analysis while the ordinary compiler sees the linked
source. This is useful for unlinked exports or duplicate native identities.

## Annotation syntax

Write `@key value` in `//`, `{ }` or `(* *)` comments within a declaration or
directly after its last token. Quote values containing spaces. Integer values
accept decimal, `$HEX`, `0xHEX` and `0XHEX`. Routine `@addr` also accepts `sub_HEX`.
Unknown, duplicate and misplaced annotations produce errors.

| Annotation | Meaning |
| --- | --- |
| `@addr` | Native routine entry or storage address |
| `@offset` | Field offset from the original instance or record start |
| `@size` | Native byte size of a type |
| `@slot` | Virtual method's byte offset from the VMT dispatch pointer |
| `@dmt` | Dynamic or message dispatch selector |
| `@partial` | An incomplete class or aggregate layout |
| `@unbound` | A source declaration without an independent native identity |
| `@indirect` | Native address of a global's compiler-generated address cell |
| `@indexrefs` | Reviewed native indexed instructions identifying array storage |
| `@identity` | Distinct analysis name for an overloaded Pascal routine |
| `@methodorder` | Class layout validation in `source` or `virtual` order |
| `@ida` | Explicit native C prototype, with `$name` as its name placeholder |
| `@nameonly` | Import a routine's name and comment with its existing IDA prototype |
| `@calls` | Native call sites receiving the declaration's ABI |
| `@stackpop` | Exceptional callee cleanup at the annotated call sites |
| `@countedstack` | A register count controlling a trailing stack argument list |
| `@codeend` | Exclusive end for an explicitly described missing IDA function |
| `@note` | Text included in the managed native comment |

The body ownership markers above are separate from declaration annotations.
Unit entries use `@unit-initialization $Address` and
`@unit-finalization $Address` beside the unit's initialization/finalization
section or managed globals. Match them by `Unit.initialization` and
`Unit.finalization`.

## Types and layout

Annotated fields have explicit native offsets. A class instance starts with its
four-byte VMT pointer and inherits its parent's known prefix. Class-valued and
interface-valued fields are pointers. Records and old-style value objects use
inline storage. Layout checking rejects conflicting fields, unknown types,
invalid sizes and unintended overlaps. Variant-record arms may share storage.

`@size` records a complete native size. `@partial` permits an incomplete layout
whose IDA representation ends after its last known field. Keep required padding
and alignment in the compilable Pascal declaration itself.

```pascal
type
  TReader = class // @partial
    _pad_04: array[0..15] of Byte; // @offset $04
    Position: Integer; // @offset $14
  end;
```

`record` and `packed record` have different compiler alignment. Select the form
that agrees with both field placement and its use in locals, arrays and
parameters. Opaque classes and interfaces can be declared forward and completed
later in the same unit. Opaque record metadata supports pointers and `var`/`out`
parameters, while inline uses require a complete size.

`@methodorder source` validates fields in offset order and newly introduced
virtual methods in slot order. `@methodorder virtual` allows the native analysis
layout to sort those declarations. The project-level `source_method_order`
setting supplies the default. The compiler follows the written Pascal order.

### Arrays, enums and sets

Fixed arrays support numeric bounds, named ordinal types and enum subranges.
Pointer aliases, scalar aliases and nested arrays retain their Pascal meaning.
Enums and sets need an explicit native `@size`.

```pascal
{$Z1}
type
  TFeature = (feature_first = 0, feature_third = 2); // @size 1
  TFeatures = set of TFeature; // @size 1
  TValues = array[1..8] of Integer;
```

Use the compiler's `$Z1`, `$Z2` or `$Z4` directive where an enum requires a
particular width. Restore the surrounding directive after a local exception.
`@size` describes the native type, while the source directive controls DCC32.
Set members use ordinal bit positions. Named aliases and subranges retain their
declared membership, including gaps between sparse enum values. Sets support up
to 256 bits subject to the declared storage and Delphi's size rounding.

Sets of one, two or four bytes have scalar register ABI representations. Larger
sets require an explicit native prototype when automatic inference cannot
describe them. Loading a set declaration from a DCU can change parameter
alignment, which a project may reproduce through its DCU build settings.

### Strings, arrays and callbacks

Use explicit `AnsiString` or `WideString` in native declarations. The IDA types
point to character data. Dynamic arrays point to their first element. Their
runtime headers and reference counts are checked separately where needed by
matching.

A named dynamic-array parameter carries one pointer. An inline `array of T`
parameter is an open array with a separate high index. `array of const` uses
`TVarRec` elements. Register-convention strings, dynamic arrays and interfaces
use a hidden result pointer when returned.

Plain procedural types occupy four bytes. Register-convention `of object`
method pointers occupy eight bytes with `Code` followed by `Data`. Value and
const method-pointer parameters use eight inline stack bytes, while `var` and
`out` pass their address. Callback signatures follow the routine ABI rules.
Non-register method pointers require additional ABI support.

Class references such as `TReaderClass = class of TReader` carry a four-byte
VMT address. The referenced class may be opaque.

## Calling conventions and methods

The default Win32 Delphi convention is `register`. Eligible scalar and pointer
arguments use EAX, EDX and ECX, followed by stack slots. `var` and `out` add
indirection. Untyped `var Buffer` and `const Buffer` also carry an address.

Floating-point arguments occupy stack storage rounded to four bytes and their
results use x87 ST(0). `Int64` and `UInt64` arguments occupy eight stack bytes
and results use EDX:EAX. These arguments leave the argument registers available
for later eligible parameters.

Value records of one, two or four bytes use scalar locations. Larger value
records are passed by address. Other small records occupy rounded stack slots.
Record results of one, two or four bytes use AL, AX or EAX, and other sizes use
a hidden result pointer. Complete type sizes are needed for inference.

Instance methods supply `Self` in EAX, leaving EDX and ECX for explicit arguments.
Class methods receive the class VMT address in EAX. Register constructors also
receive an allocation flag in DL and return the instance in EAX. Destructors
receive destruction flags in DL. Nested routines add a parent-frame pointer
whose cleanup belongs to the caller.

Scalar/pointer `cdecl` and `stdcall` declarations are supported, including
floating-point and 64-bit values. For an unsupported or unusual ABI, supply
the complete native prototype.

```pascal
procedure Special; // @addr $00401200 @ida "void __usercall $name(void *context@<eax>);"
```

Non-void `__usercall` and `__userpurge` signatures need an explicit return
location, such as `$name@<eax>` or `$name@<al>`. `check` validates the supported
signature rules and IDA validates the full C declaration during synchronization.
`@nameonly` is available while a routine's ABI is unresolved.

IDA represents ten-byte `Extended` parameters with `_TBYTE` in twelve-byte stack
slots. Its x87 result representation uses `double`, with the precision limit
imposed by Hex-Rays' register model.

### Dispatch and overloads

Virtual and override methods use `@slot` for a verified VMT byte offset.
Nonnegative offsets must be four-byte aligned. Fixed negative TObject slots are
accepted for the corresponding addressed override, including its required name
and routine kind. Descendants inherit known signatures and overrides must agree
with the inherited slot.

Abstract methods carry `@slot` or a dynamic `@dmt` without a native address.
Dynamic selectors are negative signed 16-bit values. Message selectors are
unsigned 16-bit values and accompany Pascal's `message` directive. Ordinary
dynamic/message declarations remain the compiler's source of dispatch tables.

COM interfaces include their GUID, parent and methods. Interface references are
four bytes, and dispatch slots follow inherited methods. `IInterface` contributes
the three COM base methods. Matching checks GUID bytes, method counts and
relocated parent metadata. Extended method RTTI remains unresolved.

Pascal overloads preserve their written names and signatures. Direct overloads
can receive distinct analysis names from their parameter types. `@identity`
supplies an explicit distinct identifier when needed, including virtual overloads
with known slots. IDA method names normally use `Class_Method`.

## Storage and references

Put globals in their owning unit and annotate the storage address. Unit-private
globals and routine-local typed constants retain their lexical scope. Stack
locals need no address annotation.

```pascal
var
  CurrentReader: TReader; // @addr $00601000
  Values: TValues; // @addr $00601004

const
  DefaultValues: TValues = (1, 2, 3, 4, 5, 6, 7, 8); // @addr $00602000
```

Initialized variables keep ordinary Pascal initializers. Matching compares the
complete declared constant and resolves supported pointer fields, including
managed strings, callbacks and referenced constants. Unresolved pointer targets
remain visible in diagnostics.

DCC32 can access cross-unit storage through an address cell. `@indirect` records
a known native cell, and matching can also discover cells through relocation
and declared storage evidence.

Biased array addressing can refer before the declared storage base. The matcher
uses declared bounds, stride and access width. When candidates overlap, use
`@indexrefs "$00401320"` to identify a reviewed native indexed instruction.
Record the bounds evidence in a nearby comment. Matching still verifies the
rebuilt reference and the complete constant's contents.

Library declarations can obtain addresses from
`reference/library_matches.json`. Catalog identities are checked against the
compiled library, including overloads and data references.

## IDA annotations

`@calls "$00401400 $00401420"` supplies the callee's ABI to reviewed native call
instructions. `@stackpop 4` overrides exceptional cleanup at those sites. Its
value must be four-byte aligned and fit the described arguments.

`@countedstack "Count:WideString"` describes a register count followed by that
many four-byte stack arguments. Append `:caller` for caller cleanup and
nearest-first stack order. These forms require a variadic `@ida` declaration,
a supported register count, and a positive immediate count from 1 to 256 in the
preceding straight-line code. Ambiguous counts stop import. `@countedstack`
cannot be combined with `@calls` or `@stackpop`.

`@codeend` can describe a missing contiguous native function whose frame entry,
call reference, decoding and final RET satisfy the importer's repair checks.
`sync diff` previews repairs and declaration changes before `sync apply` writes
them. Managed names, comments and types use a saved baseline so independent IDA
edits appear as conflicts. Resolve them in the source or select a source value
with `--take-header KEY`; see the [IDA workflow](matching.md#ida).

Use prose comments for contracts, ownership, encodings and uncertain meanings.
Keep native evidence beside the relevant declaration and use the project's
research documentation for longer investigations.
