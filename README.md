# MAX4 finite-data jets

Companion to **A white rabbit in a minimal black box**: a short article and a separate Lean project about the gap between exact global representation and exact finite-data interpolation.

The article draft is `docs/ARTICLE.md`. The proof appendix is `docs/PROOFS.md`; the detailed minimality proof map is `docs/MINIMALITY_PROOF_MAP.txt`.

The model has real weights and biases, two hidden ReLU layers, a scalar affine output, and no skip connections. A gradient is a classical Fréchet derivative, including at a query where MAX4 itself may be nondifferentiable.

The standalone Lean package checks the following results:

- No one-hidden-layer ReLU network computes MAX4 globally, even with an affine skip.
- For biased shallow MAX2 networks without a skip, fitting every finite MAX2 sample requires exactly width two; representing MAX2 globally requires exactly width three.
- Global MAX4 representation at two hidden layers is possible exactly at widths `h1 ≥ 6`, `h2 ≥ 3`.
- Every finite MAX4-labelled dataset admits an exact `(4,2)` interpolant. This does not mean arbitrary labels can be fitted.
- At `(6,3)`, every finite MAX4-labelled dataset and every unseen query admit any prescribed output.
- At `(6,3)`, joint arbitrary output and gradient are checked when the query has at most two maximizing coordinates and the requested output differs from MAX4 there. The same network can equal MAX4 on a neighborhood of every training input; unique-max training gradients remain the winning coordinate vector.
- A secondary `(7,5)` construction gives joint arbitrary output and gradient for every unseen query and every requested output.

The full joint `(6,3)` theorem remains open. Minimality refers to global MAX4 representation at the minimum hidden depth, not to the minimum architecture of each interpolant's own realized function.

**Package status:** independent build and exact type/axiom verification passed on VCA-CPU, allocation `49518384`. All exported declarations use only `propext`, `Classical.choice`, and `Quot.sound`. `Verification/BUILD.txt`, `Verification/CLAIMS.txt`, and `Verification/SOURCE_SHA256SUMS` record the commands, claims, and source identity. `PROVENANCE.md` records the extraction and dependency versions.

The sample-germ theorem uses one unified pair-dominance construction for both unique and double maxima. Its independent helper/proof files total 373 lines over the shared base imports. The package excludes the unrelated caterpillar and finite-valued logic developments.

All verification runs on allocated VCA-CPU compute nodes. GitHub Actions must remain disabled; this repository contains no Actions workflow. No public release or LessWrong publication has been made.
