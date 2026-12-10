# Cross-version comparison work

Cross-version assignment combines instruction similarity with calls,
registrations, class ownership and data references. Identical bodies can belong
to different methods, wrappers or library routines, so ambiguous candidates stay
unassigned.

## Remaining cases

- Duplicate routines whose calls, registrations and class metadata do not
  distinguish them may need additional data-reference evidence.
- Cross-compiler RTL/VCL assignments need stronger checks against independent
  linker-map identities, particularly where inlining and helper extraction
  change caller structure.
- Wrappers can have a correct leading candidate without enough independent
  evidence to assign it. Improve support for these cases while preventing an
  outlined helper from claiming its caller's identity.

## Evaluation

Use independent linker-map identities or a reviewed address crosswalk. Hide
target names and unit labels when evaluating inference, and compare through an
intermediate build when available. Report correct, wrong and unresolved
identities against the same inputs; assignment count alone does not measure
accuracy. Keep target-specific benchmark results in the consuming project.

Preserve checks for sibling assignment, repeated call sites, registrations, VMT
ownership, translated literals, moved blocks and conflicting matches when
changing acceptance rules. Ranking caches must be invalidated when assignments
or supporting binding evidence change. Joint sibling assignment uses a
polynomial assignment solver with explicit unmatched candidates.

See the [comparison workflow](../../../docs/matching.md#cross-version-comparison)
for commands and report semantics.
