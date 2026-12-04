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
The split Core/Unified pair remains the primary public dependency for the
stronger all-sample-germ result on the at-most-two query stratum.  The
universal theorem's unique-query branch instead uses the smaller
`UniqueActiveHatMinimalAlgebra.lean` and `UniqueActiveHatMinimalFull.lean`
proofs, with SHA-256 values
`db916fd96938a7d24c6f39e8941db91fdbc98e73c055a8a3272024051c16f85d`
and
`b08fdb7ef2a6c3b88174241efe18874f4c8c1e98b0bea0982829a7208d587407`.
Their VCA-CPU checkpoint receipt has SHA-256
`66d56e880d4c1f589ca9717e1b2ced7e04b4ea675806dc1d51265a4173b5ba8b`.
The older duplicated `ActiveHatSampleGerms.lean` proof is no longer in the
standalone dependency closure.  A stale source-draft sentence in the minimal
algebra file is left byte-identical; this provenance record and the receipt
give its checked status.

The universal finite-value joint-jet theorem is a direct projection of the
stronger symmetric affine-germ theorem described below.  It removes every
hypothesis on the number of maximizing query coordinates while retaining the
necessary checked condition that the prescribed query output differs from
`MAX4`.  The earlier raw universal and permutation wrappers are therefore no
longer in the standalone closure.  Their underlying raw construction and
signed probe remain dependencies of the normal-form and Gaussian results.
They have upstream SHA-256 values
`489f43557a119469695febc1edc4ee445ccbb4b01b42645122574de13ecdcb32`
and
`469e24dab32e585b5452f70ce2f31958fa4f18d2add893b2b670adb38ecdade0`,
and package-local SHA-256 values
`ff48904c801318bec27a6d2e7c2f920fe7067628d7209329e0d4962c1cd4f4fd`
and
`2df1bb07c886764dcd27f5001ee5417ab0d46c7148b3379443972d8464dd07d0`.
The only package-local changes replace stale draft-status docstrings with the
status established by the dependency-aware VCA-CPU replays; theorem and proof
text is unchanged.

`GeneralQuadSymmetricUniversalSampleGerms.lean` (SHA-256
`1cf40da7e3c98e34ce528684464d5caf745a9720030f2598ac48ed276174783b`)
strengthens the universal wrong-output theorem at both the query and sample
points.  For an arbitrary finite sample, including tied inputs, it preserves
the complete `MAX4` germ and hence the correct standard-basis derivative at
every sampled input with a unique maximizer.  It simultaneously realizes the
complete prescribed affine germ at the omitted query.  It makes no germ or
derivative assertion at tied sampled inputs.

The tied-query construction is a swap-symmetric capped-ramp proof.  Its
compiler, core, physical `(6,3)` consumer, local branch elimination, strict
route, sample assembler, and permutation wrapper have SHA-256 values
`ba170cb1b0d1f1de5cc3ef302c40c5a9cadc8597d686ca6ef762637103852870`,
`bb5a4516d6757b931c818e9c5a910a570c84bdc0179959e2acee3bcf6cc5e1b1`,
`194a854ed7b5b9e39137b78c088d46abb6b5e02fbe24cd18b32403fc970b520c`,
`052fd13030dfe52715f464281c1bb9d556b7268ccc1ba167cddf0b0adf84051f`,
`f557f70adb6d9952802530578c0eb6d71f1419f75d282b57b9ab79985f794fef`,
`7d34bfdd897cead6f5cfe85252239c535914c6cfbfc0fd66e0db137b61797894`,
and
`bdb6770e8d36abb8d398174a08039c52b8701ef501fdf65943bbc0407929be92`.
The checked core/consumer receipt has SHA-256
`dfb81742a90c54805f3f93e41476274d534ea007caf60f2ab9da95567cf90e03`;
the universal receipt has SHA-256
`bd44897527604b01b7ffaf6c2d00b9c76f7f45e7401ec0646bddfc47ac938ad7`.
All ten replacement sources are vendored byte-identically.  This removes the
five older active-hat/raw sample-germ modules and two raw universal wrapper
modules from the standalone closure; the shared raw joint construction
remains because the normal-form and Gaussian results still use it.

The checked construction explanation is completed by
`GeneralQuadRawJointRampNormalForm.lean` (SHA-256
`04bed77474da480849ba2cb9d41a97ea480db75039badc99423928df0078f698`).
It rewrites the signed raw pair as two truncated ramps and proves the low,
high, central, and overflow regimes used to read the construction. Its sole
new proof dependency is `GeneralQuadRawJointSmallRisk.lean` (SHA-256
`ab8f28b750892bff789594571cd063a7a6a70767aae16d7659f4c1fd3dd581ab`).
These internal scalar normal forms are compiled with the public module but
are intentionally kept out of the paper-facing theorem type.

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

`FixedJetCarrierExactGaussianRisksPermutation.lean` (SHA-256
`413c570e99bc79fa697913dfc87fef924bf67949f06475a4b9767b19ee62dcc7`)
strengthens this on the one-or-two-maximizer query stratum: after fixing an
arbitrary wrong query output, arbitrary query gradient, and the complete
`MAX4` germ at every sampled point, every strictly positive Gaussian MSE is
attained by a `(6,3)` network. Its checked pair-dominant and small-risk roots
have SHA-256 values
`8c2cea53e0b4ab7e2f1494bd6320212cce77c90b8c248eb325b0a554cbff1fda`
and
`3e166f42f3188b06a7015b769b65afa6d3d5e634563c880002045d546931910b`.
The result does not include zero risk: the theorem assumes both a query
output different from `MAX4` and a target risk `R > 0`.
One analytic dependency, `ContinuousNetworkMaximumRisk.lean`, renames its
local first-countability instance to avoid a declaration-name collision with
the previously vendored sample-component module. Its upstream SHA-256 is
`011ffc496a9b4e08857c9b309d757e02793eb35120ef62e1f38d917dbbf9e852` and
its package-local SHA-256 is
`b4ede1a4eeda6e884ac2a1f1795f713d5b4ec5ce2d0c252fc17f5d88400b967b`.
Only the private helper name changes; its type, body, and all theorem
statements are unchanged.

The universal all-output affine-germ upper bound at widths `(6,4)` is
vendored through `TwoLevelHat64Unique.lean` (SHA-256
`cce92684458a553ed1875edb73d7e2a30e0042bdcac64e7937338650f3bc1da6`)
and `TwoLevelHat64Universal.lean` (upstream SHA-256
`6bf0c5abe5d9002d7a3624bf27e839b0c4bdda613850ddcccd29aaaac71d6958`;
package-local SHA-256
`afab41de48cf5cabb5cbf8daccb61e345e79f0930a4a7cc6653b696686a09399`).
The sole package-local change replaces the broad
`MaxCaterpillar.Compilation` import with the already-vendored
`MaxCaterpillar.Frontier.Constructions`, which is the module that defines and
proves evaluation preservation for `Network.padSecond`; theorem and proof
text is unchanged.  The VCA-CPU checkpoint receipt has SHA-256
`0aa1a06f266cbe87c5621260af0e699a9d042d0bc78d6c0efe18816881843207`.
This gives a direct canonical proof of the full affine-germ statement.  The
weaker universal `(6,4)` value-and-gradient upper bound was already implicit
in the older signed unique-query construction together with padding of the
off-target and tied-query `(6,3)` cases, although it had no named literal
wrapper.  That historical composition was separately replayed in Lean; its
receipt has SHA-256
`1d9c001b598d9ef3d359e74485f73dc03b67c0caaf3f9e8f2f860dcb9d70d5aa`.
The later nonlinear-router theorem below supersedes this as a width upper
bound; the two-level hat remains a simpler direct `(6,4)` compiler.

`SignedTransmitter63.lean` (SHA-256
`472cb759465563a2ea3a581c3ac068c31c786104c050225b43c781d825381ae7`)
adds two correct-output results at the globally minimal widths `(6,3)`.  At
every omitted query, including every tie pattern, it realizes the correct
`MAX4` value with zero input gradient while preserving exact sample values
and complete `MAX4` germs at uniquely maximized samples.  At a uniquely
maximized query, it realizes half the winning-coordinate gradient and
preserves complete `MAX4` germs at every sample, including tied samples.  It
combines with the off-target theorem to give every real query output with
zero query gradient.  By itself it does not prove an arbitrary prescribed
gradient at correct query output.  The source is vendored byte-identically;
its VCA-CPU checkpoint receipt has
SHA-256
`cfbb64bbc6c9c01dc2363315a37fab1534647f02f5df3c589d8f484d07caf91f`.

The unrestricted universal affine-germ theorem at the globally minimal
widths `(6,3)` is vendored through
`nonlinear_router/NonlinearRouter63Base.lean`,
`nonlinear_router/NonlinearRouter63.lean`, and
`NonlinearRouterUniversal.lean`.  Their upstream SHA-256 values are
`08573d50e8b4bd3d4bf9e0ed46e2371298dee8fba1d63db9cdc92baf82b4fdff`,
`059ef7b880910b4b9e3aa1a834eced8b54ab6cbc88adb7692337b5dd36f5443d`,
and
`6c826ceb4a5d8d948687c89b06182985c8682f7cfcc257981b0302a6f39c248a`.
The Base file has package-local SHA-256
`4c7c967935b8e8bc4bacfa55b2ac3f49d29eac45954d58ca4c366fe9d3c7c565`:
its sole local change replaces an import of the explanatory scalar
`NonlinearRouterCore` with the already-vendored `SignedTransmitter63`, which
is the actual declaration dependency.  The scalar Core is therefore omitted;
the universal wrapper is byte-identical.  The package-local compiler SHA-256
is
`450dd80a2d112915ca311351aeac24a61aaaceed83cacb2251d46fac4298ec38`;
its sole change from the upstream compiler is replacing a stale draft-status
sentence with pointers to the package verification receipts.  The canonical and
universal VCA-CPU receipts have SHA-256 values
`6cb796c04a68ce4754bfb4c2c1ca339fb14671b977aadd0ee315313a18b9c3c0`
and
`ebbd74407e05cc2dca56ad20e7cd92615ae65787b4b6beb8290a64555d581a95`.
These receipts supersede stale draft-status docstrings in the frozen sources.

The final direct arbitrary-output compiler adds the sources
`nonlinear_router/NonlinearRouterAllOutputAlgebra.lean`,
`nonlinear_router/NonlinearRouterAllOutput63.lean`, and
`NonlinearRouterDirectUniversal.lean`, with SHA-256 values
`c162f4bdc4eb07a95893d585b4faa0f9885b30429e1611c6ad4036b369e0d769`,
`24c4bb47bc9d49acec882d33b65d3a804d98c05d01c4230375f1c34413ef04dc`,
and
`9d721578d276fac88083251fc82a15900ade2140b3bb0068409c31fa3836ef74`.
The algebra and universal wrapper are byte-identical.  The package-local
SHA-256 of `NonlinearRouterAllOutput63.lean` is
`4e5ce0188ae9d9e5aee16284f5f5700d389e69d4c6028cbb4e45432895e4279b`;
as for the earlier compiler, its sole change replaces the stale draft-status
sentence with pointers to the package verification receipts.
Its algebra and direct-universal VCA-CPU receipts have SHA-256 values
`2f9d3537cf2bc31aea9c874abf31e788943db4cfbb00057e8c9d336c90d24a81`
and
`0946da607fe93d629b754ffaddbe8401391f2849bbe74b900d417604de7213aa`.
The separate all-output permutation experiment is not vendored:
`NonlinearRouterDirectUniversal.lean` contains its own checked permutation
argument.

For every finite sample, every omitted query, every real output, and every
input gradient, the direct theorem produces a `(6,3)` network fitting all
sample values, preserving complete `MAX4` germs at uniquely maximized
samples, and realizing the complete prescribed affine query germ.  At a
uniquely maximized query it preserves complete `MAX4` germs at every sample,
including tied samples.  Its universal proof uses only the geometric
unique-versus-tied query split.  The earlier three-source wrapper remains
vendored for source and API compatibility, but the public unrestricted
facades now use the direct theorem.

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

The tied-query `(6,3)` jet chart uses four byte-identical sources:
`GeneralQuadSymmetricOutputLine.lean`,
`GeneralQuadSymmetricJetEmbedding.lean`,
`GeneralQuadSymmetricJetEmbeddingPermutation.lean`, and
`GeneralQuadSymmetricJetFunctionalEmbedding.lean`, with SHA-256 values
`978068ec02de01997e72597e5e14215e2e2a9fb73ece85cd33434a2a5f9db8c7`,
`97a50c5497d61990dfb0f3108d54935b85cb84abc12cc30ad9bd9a192a0962de`,
`abeb009273abcc5202eab0506a2edd75e5656b2211b84f85b28250b65cae4a60`,
and
`18e6d2d46c29a81f05bc558e6150f6f11fa9930a8403016933f5e0e79cef50c9`.
Their VCA-CPU receipt SHA-256 values are respectively
`448105f41886f539ee9ee877a4c2bb79d162570d7c1081a52589e17f5978034f`,
`aed52a856b89326e541e730d45a918442e8d9ea3169b8faadc0b70200a144c14`,
and
`e18d8186253277981992d16f55508d5fde630f9d02d6727dc5d6639567fbc192`
(the embedding receipt also covers its permutation wrapper).  The checked
chart is a physical-parameter embedding of `Point4 × Real ≅ ℝ⁵`, and its
realization map is injective.  Thus its five directions change the global
function.  This is a certified subset of the fiber, not a dimension or
component classification of the whole fiber.

The all-query component chart is vendored through seven byte-identical
sources in
`research/fiber_questions_20261203/q1_connectivity/router_component`:

- `UniqueRouterContinuousScale.lean` — SHA-256
  `80568577305601e81d23c1457eab5f038a2ef3243fd0ce021bc3aeb9bcb6921c`,
- `UniqueRouterRecovery.lean` — SHA-256
  `593ca818dd6abc84585804cee203954225515e1fd563de87a87d819c6e5a7658`,
- `UniqueRouterSemantics.lean` — SHA-256
  `70ef2981afa01f831ca8d55bf33a64b15d5287c0ae7737b427306d050b098a1a`,
- `UniqueRouterJetEmbedding.lean` — SHA-256
  `44335cf8af5c251eca0d84ab14d7ed4cd434326deb19aa3366a99aa3b1979b33`,
- `UniqueRouterJetComponent.lean` — SHA-256
  `03d7934db07318261f2fe98401f3adef812b76ce8dfc78f9c3a6bcf412bde76e`,
- `UniqueRouterJetComponentPermutation.lean` — SHA-256
  `1e12b8e98254e97c4cf81a2899cfa38d9441bea6afb4703e79d157f001b42fd8`,
- `UniversalEmbeddedJetChart.lean` — SHA-256
  `29a05110b6ebb0a7ba18d85992a105143cbd69bb102ef8bf5a5de70c95eecae9`.

The final VCA-CPU receipt has SHA-256
`da322a9508905bbde15659d9026eb6f0d0f61c676eed49a37e276fd6ecc3b2a9`.
The package keeps the checked source byte-identical.  For every finite sample
and every omitted query, the result exhibits one component of the physical
`(6,3)` empirical fiber containing an embedded copy of `Point4 × Real` whose
query affine-germ coordinate is onto.  The public facade strengthens the
ambient set of the displayed paths to networks that also preserve the full
`MAX4` germ at each uniquely maximized sample, directly from the chart's
fields.  It does not assert connectivity of the whole fiber, access from an
arbitrary interpolant, or the same property for every component.

The fiber-geometry layer vendors six further checked families:

- `ThresholdRescalingEmbedding42.lean` (SHA-256
  `fa32546e255b26dfe4aaaf2e7f05ae03f70d78fe887e0094a4758d6fe3bc96d3`)
  embeds a seven-parameter half-space into every finite `(4,2)` MAX4 fiber;
- `Max63SampleComponentAllGaussianRisks.lean` (SHA-256
  `d7e4abc4d0688f3a7596c75cbf609fa715c61a8898966aa849eaeb659810cdd4`)
  realizes every nonnegative Gaussian MSE in the canonical global network's
  `(6,3)` sample-germ path component;
- `ConstantLabelFiber.lean` (upstream SHA-256
  `32557204fb996307b4f3c99f38b2e1e0870cebf9c92f51e0d0556dfdaec4a60b`;
  package-local SHA-256
  `94cd3163bd62baee9fb7c9f9aaeb6d92e8c32075fcda2336fbc3b997e0c5ee2d`,
  differing only by removal of one surplus blank line at end of file)
  contracts constant-label and constant-function fibers and identifies the
  one-observation fiber with the output-bias-free parameter product;
- `AbsFunctionFiberDisconnected.lean` (SHA-256
  `b88a520456f775ccd7b71c772a7a2e14f86a455aa1665e86948386ab43ac7109`)
  separates two all-input absolute-value components which an explicit
  two-sample empirical path joins;
- `EmpiricalFiberSemialgebraic.lean` (SHA-256
  `a615a24699e39b1f136f3ce31ea86728311c9870ae1d4ff25d678b60b6889e52`)
  proves semialgebraicity of every finite empirical parameter fiber by an
  explicit finite observed-gate decomposition;
- `NonclosedTrueJetFiber.lean` (SHA-256
  `50ff5f8d36e398642bfe55b11a9d653205c64c889b3c53861896829a27ed26f0`)
  gives a fixed-width one-dimensional true value-and-input-gradient fiber
  which is not closed in physical parameter space.

These are statements about unquotiented physical parameter space. The
embedded chart is a dimension lower bound for a subset, not a complete
fiber-dimension theorem; the checked paths do not assert connectedness of an
entire fiber. No global Tarski--Seidenberg result for all-input function
fibers is included in the exported claims.

One vendored dependency, `ActualPolynomialCellBridge.lean`, differs from its
upstream source (SHA-256
`943c6381259b3a6272fba20d520b56b551106c173569ae5782ad4799f25e9aa6`)
only by a larger `synthInstance.maxHeartbeats` option. A cold standalone build
needs this budget for a final set-extensionality simplification; no
declaration or proof term is changed. Its package-local identity is recorded
by the source manifest.

The dependency is pinned to Lean `v4.4.0` and Mathlib revision
`cf8e23a62939ed7cc530fbb68e83539730f32f86`. A local `.lake/packages` symlink
may be used as an untracked dependency cache; the package's own source modules
are rebuilt into its own `.lake/build` directory.

Verification was run on the VCA-CPU cluster.  The final package build and
Claims replay, including the `(6,4)` sources, used Slurm job `49584755` on
node `vca-mdc-0202-16.fe.hhi.de`; earlier package phases used job `49518384`
on node `vca-mdc-0203-05.fe.hhi.de`.  Ambient `LEAN_PATH` and `LEAN_SRC_PATH`
were unset. `Verification/BUILD.txt` records the commands, and
`Verification/CLAIMS.txt` records exact theorem types and axiom reports. Every
exported claim depends only on `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx`, `native_decide`, or project-specific axiom.

No license is asserted here. Publication should add a license only after the
owner has selected one and confirmed compatibility with the source lineage.
