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

The Gaussian population-error layer uses the canonical product law
`Measure.pi (fun _ : Fin N => gaussianReal 0 1)` from
`GaussianMeasure.lean`.  Its analytic closure consists of Gaussian moments,
linear-growth integrability, full-support risk bounds, and the two exact
finite-data constructions.  In particular, the three headline vendored
sources are byte-identical to the checked research files:

- `GaussianZeroRiskMinimality.lean` (SHA-256
  `9dac480f59dd64bafa91ba42e57dedc8be904c266de00ca65e87eead4ccd5a0f`),
- `GaussianThresholdApproximation.lean` (SHA-256
  `5801c5afc894de675131c0ea3ca65790a13b4ca7be54657df4b33cae8270f8cb`),
- `FixedGradientGaussianDoubleMax.lean` (SHA-256
  `fea28b915030fdae628889f8fc375b67582b54a82128eba2dbf3557051219e3c`).

The fixed-gradient theorem holds the derivative at the query fixed while the
Gaussian MSE is unbounded; it does not prescribe a common query output for
the family.

The exact finite-interpolation width boundary is vendored through
`FiniteMax4WidthMinimality.lean` (SHA-256
`cd1d238d10508fee0c316e98e2e629a01635a69537295a43522f1b4e8b925046`).
Its compactification argument rules out every fixed shallow width, its
width-one reduction rules out every two-hidden architecture with second
hidden width one, and its moment-curve witness forces first hidden width at
least four. Together with the threshold construction and width padding, this
proves the exact finite boundary `(4,2)`.

`Max63SampleJetPath.lean` (SHA-256
`996df0e13aaf252cd1425866679f1efcf098483fc66f2b0ab080735d0fa27756`)
adds an explicit continuous parameter path inside the complete sample-germ
fiber. It proves existence of one such path, not path connectedness of the
whole fiber. `DistributionThresholdApproximation.lean` (SHA-256
`6fea6f80f3526504d0fe437720657eac382f2328e1b7f86f0cc22ccd5c0a4a6d`)
extends threshold approximation to arbitrary probability laws with finite
coordinate second moments and proves that the standard-Gaussian risk
infimum over the entire `(4,2)` sample fiber is zero but unattained.

None of these results asserts arbitrary prescribed query output at widths
`(4,2)`; that stronger question remains outside the verified claims.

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
