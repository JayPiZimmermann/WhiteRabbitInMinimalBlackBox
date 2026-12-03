# Provenance and verification boundary

This package is a source-level extraction from the local `MaxCaterpillar`
development at commit
`e39c3488a9f05369de1b49523bc19043baabf490`. Because the source worktree also
contained ongoing research changes, the authoritative identity of every
included Lean source is the per-file SHA-256 manifest in
`Verification/SOURCE_SHA256SUMS`, not the commit alone.

The vendored modules under `MaxCaterpillar/`, `MaxNN/`, and
`research/finite_sample_fibers_20261202/` are the local proof closure of the
public `Max4Jets` facade. Two files are deliberate dependency extractions:

- `MaxCaterpillar/Definitions.lean` retains only the canonical point type,
  scalar ReLU, biased two-hidden-layer network, evaluator, and coordinatewise
  maximum used by these theorems.
- `MaxCaterpillar/Frontier/Constructions.lean` retains the explicit MAX3/MAX4
  networks and the width-padding lemmas, without importing the unrelated
  caterpillar compiler.

The main strengthened sample-germ source
`research/finite_sample_fibers_20261202/ActiveHatSampleGerms.lean` has SHA-256
`581512588cc55686446a23c2d4607ef9fefea5271b086222b1127e576c7f896b`.

The dependency is pinned to Lean `v4.4.0` and Mathlib revision
`cf8e23a62939ed7cc530fbb68e83539730f32f86`. A local `.lake/packages` symlink
may be used as an untracked dependency cache; the package's own source modules
are rebuilt into its own `.lake/build` directory.

Verification was run on the VCA-CPU cluster, Slurm job `49518384`, node
`vca-mdc-0203-05.fe.hhi.de`, with ambient `LEAN_PATH` and `LEAN_SRC_PATH`
unset. `Verification/BUILD.txt` records the commands, and
`Verification/CLAIMS.txt` records exact theorem types and axiom reports. Every
exported claim depends only on `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx`, `native_decide`, or project-specific axiom.

No license is asserted here. Publication should add a license only after the
owner has selected one and confirmed compatibility with the source lineage.
