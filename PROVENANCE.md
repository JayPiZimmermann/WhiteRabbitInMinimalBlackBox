# Provenance

The `Max4` library is a compact companion to the post *Constructing a backdoor in a minimal network*. Its mathematical model is defined once in [Max4/Basic.lean](Max4/Basic.lean). Every article proof and its non-Mathlib dependencies are present in this repository.

The initial source extraction (about 29,700 lines in 165 files) is preserved in git history at `7b50f3e`. The compact package introduced by `5ccca1d` replaced it with direct proofs of the threshold construction, finite-width frontier, hidden patch, and Gaussian results. Its global theorem proved only a weaker five-neuron lower bound, leaving the sharp-width footnote external.

The current migration brings the sharp-width proof from the sibling `MaxCaterpillar` development into `Max4/Internal/Global/`. The source checkout was at `e39c3488a9f05369de1b49523bc19043baabf490`; the copied source contents are fingerprinted in `Verification/UPSTREAM_SHA256SUMS`. The modules originate in its frontier Basic, Asymptotics, FirstWidth, SecondWidth, and Constructions files. Only the MAX4 construction and required lower-bound lemmas are retained. The source checkout itself remains intact because other developments depend on it.

Changes made during the migration:

- Reuse `Max4.Network`, `Network.eval`, `relu`, padding, and the shared scalar identities; do not introduce a second biased network model.
- Keep the bias-free proof representation internal, with `Network.zeroBias_eval` proving its evaluation bridge. `maximum_four` identifies the internal positive-arity maximum with the public `max4`.
- Export `max4_widths_iff` and `no_one_hidden_max4` through the canonical definitions. Derive the Gaussian obstruction from the sharp bound; remove the separate weaker proof.
- Remove unused lemmas and MAX3-only results rather than importing a research library wholesale. Adapt arithmetic tactics and computability annotations to the pinned Lean version.
- Update the footnotes and proof notes to the actual local declarations. Retire the obsolete alternative-proof catalog and broader research claims from the current documentation.

The finite-width proof uses explicit finite counting, not the older compactness argument. The hidden-patch proof has two necessary cases (unique and tied query) assembled by one universal theorem; no alternative wider construction is retained.

Dependencies are Lean `v4.4.0` and Mathlib `v4.4.0` at `cf8e23a62939ed7cc530fbb68e83539730f32f86`, plus the transitive pins in `lake-manifest.json`. Only those external libraries are required. No absolute path or sibling package occurs in the Lake configuration or imports.

Current verification evidence is in [Verification/BUILD.txt](Verification/BUILD.txt), [CLAIMS.txt](Verification/CLAIMS.txt), [TRUST_SCAN.txt](Verification/TRUST_SCAN.txt), and [SOURCE_SHA256SUMS](Verification/SOURCE_SHA256SUMS). Verification runs on the VCA-CPU allocation identified in the build receipt. Earlier workstation receipts apply only to their historical source snapshots.
