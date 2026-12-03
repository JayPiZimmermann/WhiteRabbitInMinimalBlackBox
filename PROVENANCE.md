# Provenance and verification boundary

This package is a source-level extraction from the local `MaxCaterpillar`
development at commit
`e39c3488a9f05369de1b49523bc19043baabf490`. Because the source worktree also
contained ongoing research changes, the authoritative identity of every
included Lean source is the per-file SHA-256 manifest in
`Verification/SOURCE_SHA256SUMS`, not the commit alone.

The vendored modules under `MaxCaterpillar/`,
`research/finite_sample_fibers_20261202/`, and the small
`research/relu_enumeration_20261202/` leaf are the local proof closure of the
public `Max4Jets` facade. Two files are deliberate dependency extractions:

- `MaxCaterpillar/Definitions.lean` retains only the canonical point type,
  scalar ReLU, biased two-hidden-layer network, evaluator, and coordinatewise
  maximum used by these theorems.
- `MaxCaterpillar/Frontier/Constructions.lean` retains the explicit MAX3/MAX4
  networks and the width-padding lemmas, without importing the unrelated
  caterpillar compiler.

The strengthened sample-germ proof is split into the independent strict-margin
core `ActiveHatSampleGermsCore.lean` (SHA-256
`cd1fe4f708947f1de32084a3b4a122c6d28f6bd88c2c467c12d0348e323b8d9c`)
and the unified pair-dominance proof `ActiveHatSampleGermsUnified.lean`
(SHA-256
`668de8434e216476bdb469f2555bf868c6e6c53db7b65cc3756104d05738daac`).
The earlier duplicated unique/double-maximum headline proof is not part of
this package.

An unused import of the finite-valued Lukasiewicz-network development was
removed from `TwoHiddenJetReplacement.lean`. Consequently no `MaxNN` source
tree is needed by the standalone closure.

The shallow `MAX2` warm-up uses the small canonical
`ShallowNetwork.lean`, the explicit three-point width-one obstruction
`MaxTwoFiniteLower.lean`, and the identity-second-layer lower-bound proof
`ShallowMax2MinimalityLight.lean`. The latter has SHA-256
`5f801b8b55b55cf72ad674e11681c59cb342dfb6450d0118701bea3274337f4f`.
This avoids the older planar-CPWL/DFS dependency chain entirely.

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
